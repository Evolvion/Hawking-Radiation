import HawkingRadiation.HotFlow
import HawkingRadiation.GaussianLimit

/-! Appendix A. The high-temperature estimate follows from convergence of
finite leads with the mass envelope (`hot_of_leads`), or directly from the
integrated logarithm (`hot_luminosity`). Gaussian ordering is proved on
finite segments by `Segment.gaussian_order`; `gaussian_limit` transfers
the resulting Jensen test to a limiting scalar spectrum. -/
