"""Check the real-frequency diagnostics in transition.csv or from --stdin.

Values are in units of s = (P0/(4 P_BB) - 1)/tau. The change on grid
refinement is a convergence diagnostic. No rounding enclosure is implied.

* rn and near give absolute slopes. near uses a lapse increase of log
  amplitude L = fraction across radius +/- 0.00005. L=0 reproduces RN.
* arc and trial give differences from RN at the same tau. The unsmoothed
  arc uses radius=0 as a placeholder. trial drops a fraction of r^2 Q
  across radius +/- delta, matching the remaining charged tail.
* u and v are ds per unit logarithmic-radius impulse in d log A and
  2(E-S) d log r. kernel converts u to ds per fractional release.
* smooth averages kernel for a layer of half-width tau at zero release.
  near-smooth averages u over the narrow lapse layer at L=0.
"""
import csv
from math import isfinite
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks.")

TABLE = Path(__file__).with_name("transition.csv")


def read(stream):
    data = {}
    for row in csv.DictReader(stream):
        kind = row["kind"]
        tau, radius, amplitude, value, change = (
            float(row[k]) for k in ("tau", "radius", "fraction", "value", "refinement_delta")
        )
        key = kind, tau, radius, amplitude
        assert key not in data and isfinite(value), key
        tolerance = {"u": 2e-9, "v": 2e-8}.get(kind, 5e-11)
        assert 0 <= change < tolerance, (key, change)
        data[key] = value
    assert len(data) == 5666, "Incomplete response table"
    return data


def bracket(label, lo, hi, a, b):
    assert a < 0 < b, label
    print(f"{label} changes sign between {lo:.8g} and {hi:.8g}"
          f" ({a:+.8g}, {b:+.8g}).")


def derivative(data, tau, radius, step, kind, prediction):
    baseline = data[kind, tau, radius, 0]
    target = data[prediction, tau, radius, 0]
    a, b, c = [(data[kind, tau, radius, h] - baseline)/h
               for h in (step, 2*step, 4*step)]
    estimate = (8*a - 6*b + c)/3
    assert abs(estimate - target) < 5e-9 and target*a > 0
    print(f"  tau={tau:g}  derivative={target:+.10g}"
          f"  extrapolated finite differences={estimate:+.10g}")


def check(data):
    print("Spherical response, floating-point diagnostics")
    lo, hi = 0.04909598, 0.04909599
    bracket("Unsmoothed arc against RN", lo, hi, data["arc", lo, 0, 1],
            data["arc", hi, 0, 1])
    assert data["arc", 0.05, 0, 1] > 0 > data["trial", 0.05, 6, 1]
    assert data["trial", 0.056, 6.4, 0.24] < 0
    for tau, radius, fraction in [(0.05, 6, 1), (0.056, 6.4, 0.24)]:
        rn = data["rn", tau, 0, 0]
        trial = rn + data["trial", tau, radius, fraction]
        print(f"  tau={tau:g}  RN={rn:.11f}  trial={trial:.11f}")
    lo, hi = 0.056789, 0.056790
    minima = []
    for t in (lo, hi):
        value, radius = min((v, r) for (k, u, r, _), v in data.items()
                            if k == "u" and u == t)
        assert radius == 6.391
        minima.append(t*value)
    bracket("Sampled minimum of dP0/du for radii 4 to 10", lo, hi, *minima)
    lo, hi = 0.056788, 0.056789
    bracket("Smooth release at 6.4", lo, hi, data["smooth", lo, 6.4, 0],
            data["smooth", hi, 6.4, 0])
    for t in (0.05675, 0.0568):
        assert abs(data["trial", t, 6.4, 0]) < 5e-11
        derivative(data, t, 6.4, 0.001, "trial", "smooth")
    derivative(data, 0.9, 1.0001, 0.0025, "near", "near-smooth")
    rn = data["near", 0.9, 1.0001, 0]
    trial = data["near", 0.9, 1.0001, 0.1]
    assert 0.9*(trial - rn) < -1.25e-6
    print(f"  tau=0.9  normalized RN={1+0.9*rn:.13f}"
          f"  near-horizon layer={1+0.9*trial:.13f}"
          f"  difference={0.9*(trial-rn):+.10g}")


if __name__ == "__main__":
    with TABLE.open() as stream:
        saved = read(stream)
    if "--stdin" in sys.argv:
        actual = read(sys.stdin)
        assert actual.keys() == saved.keys(), "Parameter grid mismatch"
        for key in saved:
            tolerance = {"u": 1e-9, "v": 2e-8}.get(key[0], 5e-11)
            assert abs(actual[key]-saved[key]) < tolerance, key
    else:
        actual = saved
    check(actual)
