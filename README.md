# Minimum scalar Hawking luminosity of cold spherical black holes

**Jan Vorel** · [jan.vorel@evolvion.com](mailto:jan.vorel@evolvion.com) · 29 December 2026

[Interactive guide](https://evolvion.github.io/Hawking-Radiation/) · [Annotated paper](https://evolvion.github.io/Hawking-Radiation/letter.html) · [Annotated supplement](https://evolvion.github.io/Hawking-Radiation/supplement.html) · [Lean explorer](https://evolvion.github.io/Hawking-Radiation/lean.html) · [Paper PDF](https://evolvion.github.io/Hawking-Radiation/Hawking-Radiation.pdf) · [Supplement PDF](https://evolvion.github.io/Hawking-Radiation/Hawking-Radiation-Supplement.pdf)

How faint can a black hole be at a given horizon area and temperature? Fixing both quantities fixes the thermal occupation numbers. Matter outside the horizon can still change how much radiation escapes.

The paper studies a neutral, massless, minimally coupled scalar on smooth, static, asymptotically flat spherical black holes in four-dimensional Einstein gravity. The matter must satisfy the dominant energy condition. The calculation uses stationary emission on a fixed background.

## Explore the results

Open the [online guide](https://evolvion.github.io/Hawking-Radiation/) in a modern browser. For offline use, download the repository and open `index.html` with the folder intact. No web server is required. JavaScript enables the controls, proof search and private notes.

- [Inspect the geometry](https://evolvion.github.io/Hawking-Radiation/#geometry). Move from the charged core through the matter layer into the Schwarzschild exterior.
- [Change the temperature](https://evolvion.github.io/Hawking-Radiation/#luminosity). Compare the computed spherical powers and spectral widths of three families at the same area and temperature.
- [Explore partial waves](https://evolvion.github.io/Hawking-Radiation/#transmission). See how angular momentum affects the transmission bound and how the dipole separates the two infima.
- [Follow the argument](https://evolvion.github.io/Hawking-Radiation/#proof). Jump from a result to the annotated equations, the corresponding PDF pages and the [formal proofs](https://evolvion.github.io/Hawking-Radiation/lean.html).

In either reader, enter an equation number such as `76`, `A1` or `S23` to jump between the article and supplement. Select a passage to see its explanation, PDF page or related proof. Notes stay in your browser when local storage is available. Export them as Markdown to keep a copy.

In the [Lean explorer](https://evolvion.github.io/Hawking-Radiation/lean.html), search for a module or theorem such as `finite_mass_expansion`. Select a line number to link to that line. [Nine starting points](https://evolvion.github.io/Hawking-Radiation/lean.html#route) connect the main results to their proofs.

## What the paper establishes

Write $\tau=4\pi r_hT_H$ and $\mathcal P_j=P_j/(4P_{\rm BB})$, with $P_{\rm BB}=(\pi^2/120)(4\pi r_h^2)T_H^4$. For both the spherical mode and the total scalar power, [Theorem 1](https://evolvion.github.io/Hawking-Radiation/letter.html#thm-main) gives

$$
\inf\mathcal P_j=1+\sigma\tau+\kappa\tau^2\log(1/\tau)+\gamma\tau^2+o(\tau^2).
$$

| Cold expansion | Linear $\sigma$ | Logarithmic $\kappa$ | Finite $\gamma$ |
|---|---:|---:|---:|
| Infimum over admissible exteriors | 2.939877223 | 3.082346598 | 4.395973738 |
| Reissner–Nordström | 3 | 20/7 | 4.065806038 |

The **2.004% reduction** applies to the linear coefficient. At $\tau=10^{-3}$, direct integration for the layer before smoothing gives a spherical power about **58 parts per million** below Reissner–Nordström. The limiting layer lies between 4.69079 and 5.35902 horizon radii. [Theorem 2](https://evolvion.github.io/Hawking-Radiation/letter.html#thm-spectrum) describes the spectral change shared by all sequences attaining the minimum linear coefficient.

[Proposition 9](https://evolvion.github.io/Hawking-Radiation/letter.html#prop-trace) shows that Reissner–Nordström uniquely maximizes the integrated logarithmic transmission loss of each partial wave. At every fixed positive temperature, [Corollary 1](https://evolvion.github.io/Hawking-Radiation/letter.html#cor-gap) separates the infima of total and spherical power. At $\tau=0.9$ their difference exceeds $0.038$ in the units above.

Two distinctions matter when interpreting those results.

- On the two [comparison families](https://evolvion.github.io/Hawking-Radiation/letter.html#sec-dipole-families), the leading dipole coefficient is $41/2016$ for Reissner–Nordström and approximately $0.02112799$ for the layer, a **3.89% increase**. The corresponding fourth-order law for the gap between the infima remains a conjecture.
- [Theorem 3](https://evolvion.github.io/Hawking-Radiation/letter.html#thm-hot) gives a smooth near-horizon layer that reduces **spherical** power by about 0.70 parts per million at $\tau=0.9$. The sign of the change in total power for that layer remains open.

## Reproduce the results

Run these commands from the repository root. The [article](paper/article.tex), [supplement](paper/supplement.tex) and [bibliography](paper/refs.bib) use REVTeX. The two vector figures are included.

| Task | Command | Requirements |
|---|---|---|
| Build both PDFs and synchronize the references | `python3 -B build.py` | Python 3 and Tectonic. Add `--offline` once its TeX resources are cached. |
| Check coefficients, temperature bounds and the cold witness | `python3 -B verify.py` | Python 3.9+, Clang or GCC with C++17, signed 128-bit integers and IEEE 754 binary64 |
| Rebuild the witness and run all interval and wave calculations | `python3 -B verify.py --regenerate --certify --experiment` | Also Node.js, `pkg-config` and FLINT 3 with Arb headers and libraries |
| Regenerate the offline guide from the paper and proofs | `python3 -B guide/generate.py` | Python 3.10+, Pandoc, Tectonic with cached resources and Poppler's `pdftoppm`. Add `--check` to compare the generated files. |

Keep Python and C++ assertions enabled. The three numerical options work independently. [Outer](checks/outer-certificate.md), [near-horizon](checks/hot-certificate.md) and [endpoint](checks/endpoint-certificate.md) notes explain the interval proofs. The [spherical](checks/scattering.csv), [variation](checks/transition.csv) and [dipole](checks/dipole.cpp) calculations provide separate numerical diagnostics. Regenerating the figure PDFs with [profile.py](paper/profile.py) and [responses.py](paper/responses.py) requires ReportLab.

### Lean verification

With Git, elan and Python installed, use the [pinned Lean toolchain](lean/lean-toolchain) and [dependencies](lean/lake-manifest.json).

```sh
cd lean
lake exe cache get
python3 -B replay.py -j 4
```

The [replay](lean/replay.py) rebuilds the project in a temporary directory, audits the declarations and runs the Lean kernel checker. After dependency setup it works offline. Allow several hours. Use `lake build` separately for interactive development.

The [proof guide](lean/README.md) maps **993 modules**, **31,585 audited declarations** and **6,016 named theorems and lemmas** to the paper. All five finite-band estimates are proved in Lean. The higher-mode extension of Proposition 9, Corollary 1 and the fourth-order dipole coefficient have analytic proofs outside Lean.

The paper identifies its proof and numerical inputs by the Git tree IDs of [lean/](lean/) (`fe53f580b03a`) and [checks/](checks/) (`3305e8de3bdd`). Run `git ls-tree HEAD lean checks` to see both full IDs.

## Licence

The original software and Lean proofs use the [MIT licence](LICENSE). The paper, supplement, figures, guide text and accompanying data use [CC BY 4.0](LICENSE-CC-BY-4.0.md).
