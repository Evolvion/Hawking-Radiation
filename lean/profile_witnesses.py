#!/usr/bin/env python3
"""Regenerate the trial coefficients in the four ProfileCert modules.

With no arguments, compare the generated declarations byte for byte with the
checked-in data. Use --emit NAME to write a declaration block to stdout.
Only Lean's residual tests are used to establish the enclosures.
"""

from argparse import ArgumentParser
from decimal import Decimal as D, localcontext
from itertools import zip_longest
from pathlib import Path

HERE = Path(__file__).resolve().parent / "HawkingRadiation"
CASES = {
    # centre, half-width, logarithmic lapse change, temperature
    "Hot": ("1.0001", "0.00005", "0.1", "0.9"),
    "Outer": ("6.4", "0.05", "0.002", "0.056"),
    "Left": ("6.4", "0.05", "0.0001", "0.05675"),
    "Right": ("6.4", "0.05", "0.0001", "0.0568"),
}
ORDER = 84
FIELD = 2**192
OPTICAL = 2**160
COMMON = 100000 * FIELD
ZERO, ONE = D(0), D(1)


def add(a, b):
    return [x + y for x, y in zip_longest(a, b, fillvalue=ZERO)]


def scale(c, a):
    return [c * x for x in a]


def convolution(a, b, i):
    return sum(a[j] * b[i - j] for j in range(max(0, i - len(b) + 1), min(i + 1, len(a))))


def product(a, b):
    return [convolution(a, b, i) for i in range(min(ORDER + 1, len(a) + len(b) - 1))]


def quotient(a, b):
    out = []
    for i in range(ORDER + 1):
        v = a[i] if i < len(a) else ZERO
        out.append((v - convolution(b, out, i)) / b[0])
    return out


def exponential(a):
    out = [a[0].exp()]
    derivative = [i * x for i, x in enumerate(a)][1:]
    for i in range(ORDER):
        out.append(convolution(derivative, out, i) / (i + 1))
    return out


def grid():
    # Four equal pieces of each dyadic strip approaching the smooth cutoff.
    positive = [D(i) / 16 for i in range(12)]
    for j in range(3, 8):
        positive.extend(ONE - D(8 - i) / (4 * 2**j) for i in range(4))
    positive.extend([ONE - ONE / 128, ONE])
    return [-t for t in positive[:0:-1]] + positive


def cutoff(x):
    if x >= ONE - ONE / 128:
        return ZERO
    if x <= -ONE + ONE / 128:
        return ONE
    return ONE / (1 + (2 * x / (1 - x * x)).exp())


def rounded(series, denominator, start, end=None):
    """Match both rounded end values by adjusting the constant and linear terms."""
    out = [D(round(x * denominator)) / denominator for x in series]
    out[0] = D(round(start * denominator)) / denominator
    if end is not None:
        out[1] += D(round(end * denominator)) / denominator - sum(out)
    while len(out) > 1 and not out[-1]:
        out.pop()
    return out


def panel(left, h, c, d, level, x0, y0):
    """Local Taylor coefficients in y with r = c + d * (left + h * y)."""
    r = [c + d * left, d * h]
    if left <= -1 or left >= ONE - ONE / 128:
        chi = [cutoff(left)] + [ZERO] * ORDER
    else:
        pos = quotient([ONE], [1 - left, -h])
        neg = quotient([ONE], [1 + left, h])
        chi = quotient([ONE], add([ONE], exponential(add(pos, scale(-1, neg)))))
    lapse = exponential(scale(-level, chi))
    inverse = exponential(scale(level, chi))

    # X = A² H / d and Y = A (B - r² - 5 r H) obey a linear pair of equations.
    ax = scale(-5 * h * d, quotient([ONE], r))
    bx = scale(-h, quotient(lapse, product(r, r)))
    ay = scale(20 * h * d * d, inverse)
    by = scale(-1, ax)
    cy = scale(-2 * h * d, product(lapse, r))
    x, y = [x0], [y0]
    for i in range(ORDER):
        dx = convolution(ax, x, i) + convolution(bx, y, i)
        dy = convolution(ay, x, i) + convolution(by, y, i) + cy[i]
        x.append(dx / (i + 1))
        y.append(dy / (i + 1))
    optical = quotient(product(lapse, r), x)
    x1, y1 = sum(x), sum(y)
    p0, p1 = cutoff(left), cutoff(left + h)
    rows = (rounded(chi, FIELD, p0, p1),
            rounded(lapse, FIELD, (-level * p0).exp(), (-level * p1).exp()),
            rounded(x, FIELD, x0, x1), rounded(y, FIELD, y0, y1),
            rounded(optical, OPTICAL, optical[0]))
    return rows, x1, y1


def integers(xs):
    return ",".join(str(round(x * COMMON)) for x in xs)


def state(s, rows, end=False):
    fields = [sum(row) if end else row[0] for row in rows[:4]]
    return "⟨" + integers([s, *fields]) + "⟩"


def declarations(name):
    c, d, level, tau = map(D, CASES[name])
    a = (-level).exp()
    q = 1 - tau / a
    r = c - d
    horizon = (r - 1) * (1 - q / r)
    x, y = a * a * horizon / d, a * (q - r * r - 5 * r * horizon)
    points, data = grid(), []
    text = [f"def parameters : Box := ⟨{integers([c, d, level, tau])}⟩\n\n"]
    for i, (left, right) in enumerate(zip(points, points[1:])):
        h = right - left
        rows, x, y = panel(left, h, c, d, level, x, y)
        data.append(rows)
        args = integers([left, h, c + d * left, d * h])
        coeffs = ",\n ".join("[" + integers(row) + "]" for row in rows)
        text.append(f"def p{i:02d} : Panel :=\n  ⟨{args},\n {coeffs}⟩\n\n")

    r, horizon = c + d, d * x
    nu = y + r * r + 5 * r * horizon
    mu = r + nu / r - horizon
    middle = points.index(0)
    lower = ",".join(f"p{i:02d}" for i in range(middle))
    upper = ",".join(f"p{i:02d}" for i in range(middle, len(data)))
    text.append(f"def start : State := {state(-1, data[0])}\n")
    text.append(f"def middle : State := {state(0, data[middle])}\n")
    text.append(f"def finish : State := {state(1, data[-1], end=True)}\n")
    text.append(f"def lower : List Panel := [{lower}]\n")
    text.append(f"def upper : List Panel := [{upper}]\n\n")
    a, q, mu, nu = [round(t * OPTICAL) for t in (a, q, mu, nu)]
    text.append(f"def ends : Ends :=\n  ⟨{a}/2^160, {q}/2^160,\n   {mu}/2^160, {nu}/2^160⟩\n")
    return "".join(text)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--emit", choices=CASES, help="print this profile's Lean declarations")
    args = parser.parse_args()
    with localcontext() as context:
        context.prec = 100
        if args.emit:
            print(declarations(args.emit), end="")
            return
        for name in CASES:
            source = (HERE / f"ProfileCert{name}.lean").read_text(encoding="utf-8")
            stored = source[source.index("def parameters"):source.index("\ndef plan : Plan")]
            trial = declarations(name)
            if stored != trial:
                i = next(i for i, (v, w) in enumerate(zip_longest(stored, trial)) if v != w)
                raise SystemExit(f"{name} profile differs at character {i + 1}")
            print(f"{name}: reproduced all {len(grid()) - 1} panels and the matching data.")


if __name__ == "__main__":
    main()
