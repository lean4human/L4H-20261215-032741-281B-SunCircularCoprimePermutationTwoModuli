import Target
import CompanionProof

theorem wishpool_target : wishpool_target_prop := by
  intro n hn htwo _
  exact CircularSums.circularCompanion n hn htwo
