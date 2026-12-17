import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Basic

def wishpool_target_prop : Prop :=
  ∀ (G : Type*) [Group G],
    (∀ g : G, IsOfFinOrder g) →
    (∃ φ : MulAut G, orderOf φ = 4 ∧ ∀ g : G, φ g = g → g = 1) →
    ∀ S : Set G, S.Finite → Finite (Subgroup.closure S)