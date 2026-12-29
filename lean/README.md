# Lean formalization of the Hawking-radiation bounds

[Paper](../Hawking-Radiation.pdf) · [Supplement](../Hawking-Radiation-Supplement.pdf) · [Full import](HawkingRadiation.lean) · [Proof index](#proof-index) · [Reproduction](#reproduction)

## What is proved

At each temperature $\tau=4\pi r_h T_H$ take the infimum of
$\mathcal P_j=P_j/(4P_{\rm BB})$ over the admissible exteriors. For both
the spherical mode and the sum over all angular modes,
[`finite_mass_expansion`](HawkingRadiation/ExteriorClass.lean) proves

$$
\inf\mathcal P_j =
1+\sigma_*\tau+\kappa_*\tau^2\log(1/\tau)+\gamma_*\tau^2+o(\tau^2)
\qquad(\tau\downarrow0).
$$

The smooth reference family has the same expansion. The comparison allows
the competing exterior to change with temperature. It does not require the
infimum to be attained at any positive temperature.

| Family | $\sigma$ | $\kappa$ | $\gamma$ |
|---|---:|---:|---:|
| Infimum and smooth reference | 2.939877223 | 3.082346598 | 4.395973738 |
| Reissner–Nordström | 3 | $20/7$ | 4.065806038 |

[`coefficient_table`](HawkingRadiation/CoefficientTable.lean) proves the decimal
rounding in this table. The same file gives bounds on both layer radii and
the quartile coefficients.

A separate proof covers **every** $0<\tau\le1$.
[`all_temperatures`](HawkingRadiation/GlobalFloor.lean) gives
$1+\tau/8<\mathcal P_0\le\mathcal P_{\rm tot}$ for each exterior.
The fixed-temperature infimum inherits a weak inequality. Restoring the
factor of four, `blackbody_infima` and `cold_of_blackbody` show that the
global infimum of $P_j/P_{\rm BB}$ is four and that every sequence
approaching it must be cold. At $\tau\ge0.65$,
[the stronger estimate](HawkingRadiation/TraceLuminosity.lean) gives
$\mathcal P_0>1.13$ with a strictly positive additional term for every
smooth metric different from Reissner–Nordström.

At any fixed $0<\tau\le1$, Reissner–Nordström uniquely maximizes
$\int_0^\infty-\log\Gamma_0(T_H k)\,dk$ over regular exteriors. A dimmer
spherical emitter must increase transmission on a set of positive
measure. The [fixed-band result](HawkingRadiation/TraceCold.lean) locates
such an increase in horizon frequency for every sequence attaining
the optimal cold slope.

The [first variation](HawkingRadiation/TransitionVariation.lean) is uniform
over all admissible profiles supported on a fixed radial annulus. It
provides a local test of Reissner–Nordström optimality. The
[five compact-band bounds](#finite-temperature-certificates) complete the
comparisons for the smooth layers and the sign of the endpoint response.

The [partial-wave trace inequality](../paper/response.tex) for $\ell\ge1$
and its consequence for the gap between the infima (Corollary 1) have
analytic proofs outside Lean. The [supplement](../paper/uniform.tex)
derives the dipole estimate at $\tau=0.9$. The independent
[integer calculation](../checks/warm.py) verifies the numerical constant.
The [fourth-order dipole term](../paper/dipole.tex) in Sec. IX E also
has an analytic proof outside Lean. It concerns two comparison families.
The leading size of the gap between the infima remains open.

## Model and scope

[`Exterior`](HawkingRadiation/Geometry.lean) uses $r_h=1$. The inputs are the
three radial field equations, the horizon conditions, positivity of the
exterior metric functions, the lapse normalization at infinity and the
dominant energy inequalities $|P|,|S|\le E$. The fields $E,P,S$ include the
factor $4\pi r^2$. The temperature is $A(1)(1+2P(1))$. The radial mass
variable is $M(r)=r(1-f(r))$, twice the mass in horizon units.

The lower comparison works directly with these hypotheses.
[`Exterior.asymptotic`](HawkingRadiation/ExteriorClass.lean) adds smoothness
up to the horizon from the right and a finite limit of $M$. The more
general `class_expansion` permits any additional restriction satisfied by
the smooth reference family at all sufficiently small temperatures.

The calculation takes the stationary Hawking law for one neutral,
massless, minimally coupled scalar on a fixed background as input.
The [spherical transmission](HawkingRadiation/HotPhysicalExterior.lean)
comes from the radial wave equation. The library proves
[almost-everywhere summability](HawkingRadiation/AngularFeasible.lean)
of the angular series, [finiteness](HawkingRadiation/AngularFinite.lean)
of its nonnegative integral and [agreement](HawkingRadiation/TotalSpectrum.lean)
with the luminosity of the total spectrum.

The reduction from Einstein's equations to this model, the quantum-field
derivation of the emission law, backreaction and other spins lie outside
the proof. The calculation does not identify a global minimizing geometry
at an arbitrary prescribed $0<\tau<1$. At $\tau=1$ the unique metric is
Schwarzschild. The new strict comparisons at positive temperature
concern the spherical mode.

## Proof index

All names are relative to `HawkingRadiation`. After building, save the
following as `Inspect.lean` in this directory and run
`lake env lean Inspect.lean` to see the statements and their axioms.

```lean
import HawkingRadiation
open HawkingRadiation

#check finite_mass_expansion
#check sharp_remainder
#check Cold.angular_rigidity
#check all_temperatures
#check Uniform.charged_log_maximal
#check Uniform.Trace.cold_band_gain
#check Response.first_variation
#check Verified.hot_band
#check Verified.near_horizon
#check Verified.outer_band
#check Verified.left_band
#check Verified.right_band
#check Verified.outer_lower
#check Verified.outer_left
#check Verified.outer_right
#check Verified.crossing
#check Verified.endpoint_band
#check Verified.negative
#check Verified.descent
#check Verified.exclusion
#check Verified.no_threshold
#print axioms sharp_expansion
#print axioms relative_quadratic
#print axioms all_temperatures
#print axioms Uniform.charged_log_maximal
#print axioms Uniform.Trace.cold_band_gain
#print axioms Uniform.high_with_deficit
#print axioms Response.first_variation
#print axioms Verified.near_horizon
#print axioms Verified.crossing
#print axioms Verified.no_threshold
```

### Theorems

- **Cold limit.** [`leastPower`](HawkingRadiation/Infimum.lean) takes the
  infimum over smooth exteriors at exactly $\tau$.
  [`Expansion`](HawkingRadiation/Expansion.lean) records the limit after
  subtracting the constant, linear and logarithmic terms.
  [`sharp_expansion` and `sharp_remainder`](HawkingRadiation/SharpExpansion.lean)
  give the closed coefficient and the vanishing scaled remainder. The
  former also covers the [extended nonnegative integral](HawkingRadiation/SharpCold.lean).
- **Spectral rigidity.** [`Cold.rigidity`](HawkingRadiation/ColdPhysical.lean)
  gives the limiting core, the mass seen at thermal radii and weighted
  $L^1$ convergence of the first spectral correction when the spherical
  slope tends to $\sigma_*$. [`Cold.local_spectrum`](HawkingRadiation/LocalSpectrum.lean)
  proves local uniform convergence for $k=\omega/T_H>0$.
  [`Cold.angular_rigidity`](HawkingRadiation/TotalSpectrum.lean) gives the
  weighted $L^1$ conclusions for both spectra at the optimal total slope.
- **Upper endpoint.** [`Response.maximal_metric` and `Response.maximal_vacuum`](HawkingRadiation/TransitionRigidity.lean)
  prove uniqueness at unit temperature.
  [`Verified.near_horizon`](HawkingRadiation/VerifiedHot.lean) gives the
  strict spherical comparison at $0.9$.
  [`Verified.descent`, `Verified.exclusion` and `Verified.no_threshold`](HawkingRadiation/VerifiedEndpoint.lean)
  prove that arbitrarily small smooth layers improve on the charged solution
  at every temperature sufficiently close to one from below. The lower edge
  of that interval remains open.

### Propositions and examples

| Paper | Proof and scope |
|---|---|
| 1. Thermal scale | [`Cold.leading`, `Cold.compact_flat` and `Cold.first_order`](HawkingRadiation/ColdPhysical.lean) give the leading bound, flatness at equality and the sharp lower slope. [`Lower`](HawkingRadiation/LowerLimit.lean) permits unbounded sequences. |
| 2. Mass and lapse | [`Exterior.finite_support_sharp`](HawkingRadiation/Barrier.lean) and [`ColdLimit.mass_lapse`](HawkingRadiation/MassLapse.lean) cover $0.59\le\lambda\le0.63$. [`optimal_pair`](HawkingRadiation/Optimum.lean) and [`Layer.smooth_minimum`](HawkingRadiation/LayerAttainment.lean) identify and realize the optimal pair in the limit. |
| 3. Equality | [`ColdLimit.support_rigidity` and `Cold.fixed_rigidity`](HawkingRadiation/FixedEqualityMeasure.lean) give convergence of fields and stress measures. [`Stability.finite_stability`](HawkingRadiation/StabilityQuantitative.lean) bounds endpoint, field and integrated stress errors. [`Cold.throat_metric`](HawkingRadiation/ThroatEquality.lean) resolves the throat. |
| 4. Spectral width | [`channel.width`](HawkingRadiation/SpectralWidth.lean) gives strict linear widening for every fixed quantile pair. Compare [`reference_ratios`](HawkingRadiation/SpectralRatios.lean) and [`channel.charged_ratios`](HawkingRadiation/ChargedShape.lean). [`Cold.charged_windows` and `Cold.charged_quantiles`](HawkingRadiation/ChargedComparison.lean) compare physical spectra directly. |
| 5. Matched families | [`Matched.uniform_bounds` and `Matched.cold_expansion`](HawkingRadiation/MatchedExpansion.lean) allow any fixed matching radius $R_b\ge4$ with the [core, metric floor and vacuum tail](HawkingRadiation/MatchedProfile.lean). The [mass, lapse and radial time offset](HawkingRadiation/MatchedUnits.lean) may vary. Both errors after the logarithm are $O(\tau^2)$ and the higher modes contribute $O(\tau^4)$. |
| 6. Quadratic comparison | [`physical_wave_estimates`, `physical_sequential` and `relative_quadratic`](HawkingRadiation/QuadraticClosure.lean) discharge the scattering and comparison hypotheses. Each infimum differs from the reference spherical power by $o(\tau^2)$. |
| 7. Finite coefficient | [`ReferenceWave.finiteStar_eq`](HawkingRadiation/HarmonicIdentity.lean) expresses the regularized coefficient using the [harmonic moment](HawkingRadiation/HarmonicProfile.lean). [`charged_spherical_expansion`](HawkingRadiation/ChargedExpansion.lean) and [`charged_total_expansion`](HawkingRadiation/ChargedAngular.lean) treat the full Reissner–Nordström family. |
| 8. Horizon freedom | [`Cold.mass_through_thermal` and `Cold.adm_lower`](HawkingRadiation/HorizonNecessity.lean) control the physical mass. [`finite_horizon_freedom` and `divergent_horizon_freedom`](HawkingRadiation/HorizonFreedom.lean) characterize all joint limits of horizon lapse, density and asymptotic mass, including divergence along the sequence. |
| 9. Logarithmic loss for $\ell=0$ | [`Uniform.logarithmic_identity` and `Uniform.charged_log_maximal`](HawkingRadiation/TraceComparison.lean) give the first trace identity and the sharp comparison including rigidity. [`Uniform.transmission_tradeoff`](HawkingRadiation/TraceTradeoff.lean) gives both strict signs on sets of positive measure. [`Uniform.Trace.cold_gain_limit`, `Uniform.Trace.cold_band_gain` and `Uniform.Trace.total_cold_band_gain`](HawkingRadiation/TraceCold.lean) localize the gain for optimal cold sequences. |
| 10. First variation | [`Response.VariationLaw`](HawkingRadiation/TransitionLaw.lean) states the uniform error. [`Response.first_variation`](HawkingRadiation/TransitionVariation.lean) proves it, including concentrating controls. [`Response.necessary`, `Response.sufficient`, `Response.strict_growth` and `Response.descent`](HawkingRadiation/TransitionOptimality.lean) test both directions for $0<\tau<1$. |

The [thin layer at five horizon radii](HawkingRadiation/ThinExample.lean)
has limiting slope [$2.94004240164974\ldots$](HawkingRadiation/ThinPrice.lean)
for both powers. Lean uses a smooth family in the charge coordinate.
The comparison with the numerical example concerns the limiting slope.
The smoothing profiles at finite temperature can differ.

### Transmission and power

[The finite-interval trace formula](HawkingRadiation/TraceLead.lean) and
[the composition estimate](HawkingRadiation/TraceGlue.lean) ensure no loss
of the integral when [both free ends are restored](HawkingRadiation/TracePhysical.lean).
The [geometric comparison](HawkingRadiation/TraceGeometry.lean) is independent
of the wave calculation. For a cold sequence attaining the optimal linear
coefficient for either power, [`Uniform.deficit_lapse` and `Uniform.cold_deficit_limit`](HawkingRadiation/TraceColdGeometry.lean)
give a nonvanishing trace deficit. [Low-frequency control](HawkingRadiation/TraceLow.lean)
and [`Uniform.charged_high_log_bound`](HawkingRadiation/TraceHigh.lean)
put a net log transmission gain of more than $10^{-3}$ in the fixed
band $10^{-4}\le\omega r_h\le100$. No numerical wave input is needed.

[The radial kernels](HawkingRadiation/TransitionKernels.lean) are continuous
in the location of the variation. [`Response.Direction.temp_cont`](HawkingRadiation/TransitionEndpoint.lean)
gives continuity in temperature through $\tau=1$ for each fixed test radius.
The smooth profiles are built from [`FiniteLayer.chi_eq`](HawkingRadiation/FiniteLayerParams.lean)
and [`FiniteLayer.Data.exists_solution` and `FiniteLayer.Data.Solves.unique`](HawkingRadiation/FiniteLayerFixed.lean).
[`FiniteLayer.inside_physical`, `FiniteLayer.outer_physical` and `FiniteLayer.speed_continuous`](HawkingRadiation/FiniteLayerFamily.lean)
check the metric, energy conditions, temperature, regularity, finite
mass and the continuity needed for the outer crossing.

### Uniform bound

The proof of Appendix A uses [eleven wall brackets split into 22 cases](HawkingRadiation/ColdBoxVerified.lean)
for $\tau\le0.11$, [31 closed intervals](HawkingRadiation/WarmVerified.lean)
from $0.11$ to $0.17$, and the remaining warm and hot estimates above that
range. Lean checks the integer witnesses in the kernel. These partitions
differ from those in the [standalone programs](../checks/).
The proof is independent of the C++ compiler and its rounding behavior.
The two-endpoint improvement [`Uniform.high_margin` and `Uniform.high_with_deficit`](HawkingRadiation/TraceLuminosity.lean)
also has a direct Lean proof.

## Finite-temperature certificates

The current library proves all five compact-band estimates needed by
the positive-temperature applications. Each result in the table has
a closed Lean proof. The older conditional theorems remain available
as intermediate steps. The [supplement](../Hawking-Radiation-Supplement.pdf#page=6)
describes an independent calculation using C++ and FLINT.

| Lean result | Quantity and retained $k$ range | Proved enclosure |
|---|---|---|
| [`Verified.hot_band`](HawkingRadiation/VerifiedHot.lean) | `hotBand` at $0.9$ on $[32(2/3)^{66},32]$ | $(-12614,-12586)$ |
| [`Verified.outer_band`](HawkingRadiation/VerifiedOuter.lean) | `outerBand 0.002 0.056` on $[36(2/3)^{86},36]$ | $(-48819,-48741)$ |
| [`Verified.left_band`](HawkingRadiation/VerifiedOuter.lean) | `outerBand 0.0001 0.05675` on the same interval | $(-159,-81)$ |
| [`Verified.right_band`](HawkingRadiation/VerifiedOuter.lean) | `outerBand 0.0001 0.05680` on the same interval | $(141,219)$ |
| [`Verified.endpoint_band`](HawkingRadiation/VerifiedEndpoint.lean) | `Response.Endpoint.band` at $1$ on $[42(2/3)^{200},42]$ | $\le -27/10^6$ |

[`FiniteLayer.outerBand` and `FiniteLayer.hotBand`](HawkingRadiation/FiniteLayerBand.lean)
include the factor $10^{10}$ on the difference of the normalized spherical
band powers, layer minus Reissner–Nordström. Before this multiplication the
[omitted frequency tails](HawkingRadiation/ThermalWindow.lean) change the
difference by less than $10^{-10}$ for the outer profile and less than
$6\times10^{-10}$ for the near-horizon profile. The endpoint bound uses
the original normalization. [`Response.Endpoint.band_error`](HawkingRadiation/TransitionConclusion.lean)
bounds the omitted response by $2\times10^{-6}$ in absolute value.

[`Verified.outer_lower`, `Verified.outer_left`, `Verified.outer_right` and
`Verified.crossing`](HawkingRadiation/VerifiedOuter.lean) give the three
outer comparisons and at least one zero for the fixed family. The sign
of the limiting response rules out a final interval of spherical
optimality below $1$. These statements concern the spherical mode.
The total luminosity of each finite-temperature example needs a separate
analysis of higher angular momenta.

### How the kernel checks the integrals

1. **Metric.** Each [layer profile](HawkingRadiation/ProfileCertPlan.lean)
   uses 66 panels. Polynomial residuals bound the error in the smooth
   cutoff, lapse, metric fields and optical speed. The
   [charged ends](HawkingRadiation/ProfileCertCharges.lean) meet these
   estimates at both edges.
2. **Waves.** [Incoming](HawkingRadiation/WaveCertCore.lean) and
   [outgoing](HawkingRadiation/WaveCertBin.lean) series give data at
   finite radii. A [panel check](HawkingRadiation/PackPanel.lean) tests
   the differential equation throughout a rectangle in radius and
   frequency. The [energy estimate](HawkingRadiation/PackEnergy.lean)
   carries the error through each step. The [matching proof](HawkingRadiation/WaveCertEvaluate.lean)
   allows independent constant phases at the two ends. The
   [endpoint calculation](HawkingRadiation/SignExit.lean) also propagates
   the first variation.
3. **Spectrum.** The [inverse modulus](HawkingRadiation/PackInverse.lean)
   and [projected variation](HawkingRadiation/PackProjection.lean) are
   checked by multiplication with their denominators. A separate
   [Planck-weight approximation](HawkingRadiation/PackPlanck.lean)
   includes the error in the approximation to $\pi$.
4. **Integration.** The [partition](HawkingRadiation/PackPartition.lean)
   uses two intervals per octave of physical frequency, with the final
   interval shortened at the cutoff. The [344 checked intervals](HawkingRadiation/Bands/)
   comprise 45 for each of the two hot spectra, 37 for each of the six
   outer spectra, and 32 for the signed response. Lean integrates the
   [polynomial moments](HawkingRadiation/PackIntegralMean.lean), adds
   [adjacent intervals](HawkingRadiation/PackTotal.lean) and accounts for
   shifts at the [ordinary](HawkingRadiation/WaveCertWindow.lean) and
   [endpoint](HawkingRadiation/SignWindow.lean) integration limits.

The [elaborator](HawkingRadiation/PackBlock.lean) proposes trial coefficients
and intermediate wave states. The kernel checks the resulting equalities
and the error estimates. Packing coefficients into integers accelerates
the calculations. The [uniqueness](HawkingRadiation/PackPoly.lean) and
[mask](HawkingRadiation/PackMask.lean) proofs ensure that a successful
integer test bounds all the polynomial coefficients, including high powers.

The [sharp interface](HawkingRadiation/NearHorizonPower.lean) is an
independent limiting check in the supplement. Its smooth resolution
and convergence are formalized. Its separate numerical premise in
[the sharp comparison](HawkingRadiation/HotTail.lean) is unnecessary
for the five applications above. The wave integrations in Fig. 2
and Tables IV–V are floating-point diagnostics.

## Reproduction

Use Git, Python 3.9 or later and Lean 4.35.0-rc3 through elan. From this
directory run

```sh
lake exe cache get
python3 -B replay.py -j 4
```

A fresh installation needs network access to obtain the [toolchain](lean-toolchain)
and [pinned packages](lake-manifest.json). With those dependencies installed,
[`replay.py`](replay.py) works offline. Use `-j 1` to compile serially.
The script checks the toolchain version and dependency revisions and
rebuilds every project module in a temporary directory with warnings as
errors. It cross-checks the source inventory against the umbrella import.

For a shorter check of the main cold theorem alone, run
`lake build HawkingRadiation.ExteriorClass` after obtaining the dependencies.
This builds the comparison and recovery proofs without the Appendix A
certificates or the finite-temperature applications.

The full verification can take several hours. For a persistent local
build, use `lake build`. The replay script performs its own clean build.
To inspect one comparison at a time, the three direct build targets are
`HawkingRadiation.VerifiedEndpoint`, `HawkingRadiation.VerifiedHot`
and `HawkingRadiation.VerifiedOuter`.

To reproduce the trial coefficients for all 264 profile panels and compare
them byte for byte with the Lean source, run
[`python3 -B profile_witnesses.py`](profile_witnesses.py) in this directory.
The option `--emit Hot` prints the near-horizon data. Lean checks the
residual bounds directly from the stored coefficients, so the proofs do
not depend on Python's decimal arithmetic.

The separate command `python3 -B verify.py --certify` in the repository
root runs the C++ interval checks for comparison with the Lean proofs.

[`Audit.lean`](Audit.lean) inspects all project constants, including private
and generated declarations. It rejects project axioms, unsafe declarations
and dependencies on axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Finally, `leanchecker` replays the fresh objects and the
script checks that the module list is complete. The Lean installation
and compiled external dependencies are trusted inputs.

This proof library contains **993 modules**, **31,585 audited declarations**
and **6,016 explicitly named public theorems and lemmas**. The module
count includes the umbrella import. The separate `Audit.lean` script
brings the number of project Lean files to 994. The declaration count
includes definitions, private constants and generated names.
