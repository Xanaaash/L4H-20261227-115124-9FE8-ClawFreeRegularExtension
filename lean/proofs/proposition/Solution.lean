import Target
import Claw.Extension

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  exact ⟨Claw.degree ((k+1)^2), fun _ _ hg hk => Claw.extension hg hk⟩
