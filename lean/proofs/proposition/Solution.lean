import Target
import PureGram

theorem wishpool_solution : wishpool_target_prop := by
  intro dA dB _ _ C _
  exact GiniPure.trace_norm_identities C
