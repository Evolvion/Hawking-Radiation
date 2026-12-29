#!/usr/bin/env python3
"""Replay the bounds and, optionally, the real-frequency tests and the interval comparisons."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import math
import os
import shlex
import shutil
import subprocess
import sys
import tempfile

CHECKS = Path(__file__).resolve().parent / "checks"


def run(*args, stdin=None):
    completed = subprocess.run(
        list(map(str, args)), cwd=CHECKS, input=stdin, stdout=subprocess.PIPE,
        check=True, timeout=1200
    )
    return completed.stdout


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def compiler():
    cxx = os.environ.get("CXX") or shutil.which("clang++") or shutil.which("g++")
    require(cxx and shutil.which(cxx), "Set CXX to a C++17 compiler (Clang or GCC).")
    macros = run(cxx, "-dM", "-E", "-x", "c++", "-", stdin=b"")
    if b"#define __clang__ " in macros:
        return cxx, ["-ffp-model=strict", "-ffp-contract=off"]
    if b"#define __GNUC__ " in macros:
        return cxx, ["-fno-fast-math", "-frounding-math", "-ffp-contract=off",
                     "-fno-unsafe-math-optimizations", "-Wno-unknown-pragmas"]
    raise RuntimeError("Unknown compiler. Use Clang or GCC with IEEE 754 binary64.")


def compile_check(name, path, strict=True, packages=()):
    cxx, rounding = compiler()
    flags = ["-std=c++17", "-Wall", "-Wextra", "-O3"]
    if strict:
        flags.extend(rounding)
    libs = []
    if packages:
        flags.extend(shlex.split(run("pkg-config", "--cflags", *packages).decode()))
        libs = shlex.split(run("pkg-config", "--libs", *packages).decode())
    binary = path / name
    run(cxx, *flags, name + ".cpp", "-o", binary, *libs)
    return binary


def check_comparisons(workdir):
    # Compare against the same five enclosures proved by the Verified modules.
    checks = [
        ("outer", "Smooth outer layer", [
            "-48819 < 10^10 (smooth band - RN band) < -48741",
            "-159 < 10^10 (smooth band - RN band) < -81",
            "141 < 10^10 (smooth band - RN band) < 219",
            "Three cold spherical power comparisons verified.",
        ]),
        ("hot", "Near-horizon layer at tau=0.9", [
            "-12614 < 10^10 (smooth band - RN band) < -12586",
            "Both spherical power decrements verified.",
        ]),
        ("endpoint", "Schwarzschild endpoint response", [
            "-27624 < 10^9 K_middle < -27612",
            "K_middle < -27 / 1000000",
            "-27626 < 10^9 K_c(1,10001/10000) < -27610",
        ]),
    ]
    for name, description, expected in checks:
        print(f"\n{description} (interval enclosure)", flush=True)
        executable = compile_check(name + "-certificate", workdir, strict=False, packages=("flint",))
        output = run(executable).decode()
        for claim in expected:
            require(claim in output.splitlines(), f"Missing {name} interval result: {claim}")
        print(output.rstrip())


def check_experiment(workdir):
    output = run(compile_check("scattering", workdir, strict=False)).decode()
    check_table(output)
    print("\nCold dipole limit and finite-frequency checks", flush=True)
    print(run(compile_check("dipole", workdir, strict=False)).decode().rstrip())
    print("\nOuter and near-horizon response tests", flush=True)
    table = run(compile_check("transition", workdir, strict=False))
    print(run(sys.executable, "-B", "transition.py", "--stdin", stdin=table).decode().rstrip())
    print("\nIndependent near-horizon scattering", flush=True)
    print(run(compile_check("horizon", workdir, strict=False)).decode().rstrip())


def check_table(output):
    rows = list(csv.DictReader(StringIO(output)))
    expected = list(csv.DictReader(StringIO((CHECKS / "scattering.csv").read_text())))
    require(len(rows) == len(expected) == 42, "Incomplete ODE table")
    for row, ref in zip(rows, expected):
        for key in ["model", "tau"]:
            require(row[key] == ref[key], "Unexpected ODE parameters")
        for key in ["s_wave_slope", "k4_slope", "width_slope"]:
            require(abs(float(row[key])-float(ref[key])) < 5e-11,
                    f"ODE mismatch at {row['model']} {row['tau']} in {key}")
        for key in ["refinement_delta", "k4_refinement_delta", "width_refinement_delta"]:
            require(0 <= float(row[key]) < 5e-11, "Unstable refinement")
    points = {(r["model"], float(r["tau"])): float(r["s_wave_slope"]) for r in rows}
    for model in ["smooth-r5", "limit-arc"]:
        for tau in [0.045, 0.05, 0.1]:
            require((points[model, tau] < points["RN", tau]) == (tau == 0.045),
                    f"Unexpected ordering at {tau} for {model}")
    slopes = {}
    for model in ["RN", "smooth-r5", "limit-arc"]:
        group = [r for r in rows if r["model"] == model]
        last = group[-1]
        slopes[model] = float(last["s_wave_slope"])
        print(f"  {model:12s}  tau={last['tau']}  slope={slopes[model]:.7f}")
    require(slopes["limit-arc"] < slopes["smooth-r5"] < slopes["RN"],
            "Unexpected ordering at the cold endpoint")
    # RN slope at k=4 tends to 4/(1-exp(-4))-1.
    rn = [r for r in rows if r["model"] == "RN"]
    require(abs(float(rn[-1]["k4_slope"])-(4/(1-math.exp(-4))-1)) < 6e-6,
            "Unexpected single-frequency limit")
    print(f"  All {len(rows)} integrations and refinements agree within tolerance.")
    # W = fractional change of the interquartile ratio divided by tau.
    print("\nSpectral width from the cumulative power")
    for model, first, logarithm in [
        ("RN", 0.0, 0.34420245930839),
        ("limit-arc", 0.0020620766771645, 0.37133294784276),
    ]:
        width = {float(r["tau"]): float(r["width_slope"])
                 for r in rows if r["model"] == model}
        observed = ((width[1e-7]-first)/1e-7 - (width[1e-6]-first)/1e-6) / math.log(10)
        require(abs(width[1e-7]-first) < 6e-7, "Unexpected width at cold endpoint")
        require(abs(observed-logarithm) < 3e-6, "Unexpected logarithmic change in width")
        print(f"  {model:12s}  W(1e-7)={width[1e-7]:.10f}  log estimate={observed:.7f}")
    print("\nIndependent quadratic coefficients and convergence")
    print(run(sys.executable, "-B", "finite.py", "--stdin", stdin=output.encode()).decode().rstrip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experiment", action="store_true", help="repeat real-frequency integration")
    parser.add_argument("--regenerate", action="store_true", help="regenerate witness in memory with Node")
    parser.add_argument("--certify", action="store_true",
                        help="run all three verified wave comparisons with FLINT 3")
    args = parser.parse_args()
    require(__debug__, "Run Python without optimization. The checks need assertions.")
    cxx, rounding = compiler()
    print("C++ compiler", run(cxx, "--version").decode().splitlines()[0])
    print("Strict floating-point flags", *rounding, flush=True)
    if args.regenerate:
        require(shutil.which("node"), "Witness regeneration requires Node.js.")
    if args.certify:
        require(shutil.which("pkg-config"), "Install pkg-config and FLINT 3 with Arb.")
        run("pkg-config", "--atleast-version=3.0", "flint")

    print("Rational enclosures of the optimal coefficients", flush=True)
    print(run(sys.executable, "-B", "optimum.py").decode().rstrip())
    print("\nInteger balls for temperature intervals and endpoints", flush=True)
    warm = run(sys.executable, "-B", "warm.py").decode().splitlines()
    require(any("warm intervals 43 " in s for s in warm), "Temperature count differs from the paper")
    require(sum(s.startswith("hot endpoint") for s in warm) == 2, "Two endpoint checks required")
    require(any(s.startswith("dipole gap at tau=0.9 ") for s in warm), "Missing dipole gap")
    print("\n".join([warm[0], *warm[-5:]]))
    witness = (CHECKS / "cold-witness.txt").read_bytes()
    if args.regenerate:
        print("\nReconstructing the proposed witness", flush=True)
        require(run("node", "cold.cjs") == witness, "Regenerated witness differs")
        print("  Exact byte match.")
    with tempfile.TemporaryDirectory(prefix="scalar-hawking-") as dirname:
        workdir = Path(dirname)
        print("\nFixed-point Schwarzschild comparison", flush=True)
        print(run(compile_check("schwarzschild", workdir)).decode().rstrip())
        print("\nOutward-rounded replay of the cold inequalities", flush=True)
        cold = run(compile_check("cold-replay", workdir), stdin=witness).decode().splitlines()
        print("\n".join(cold[-3:]))
        if args.certify:
            version = run("pkg-config", "--modversion", "flint").decode().strip()
            print("\nInterval arithmetic with FLINT", version, flush=True)
            check_comparisons(workdir)
        if args.experiment:
            print("\nIndependent ODE experiment (floating point)", flush=True)
            check_experiment(workdir)
    print("\nAll requested checks passed.")


if __name__ == "__main__":
    main()
