import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/- The power correction follows the argument of ElonSG in
https://github.com/lean4human/L4H-20261217-173118-DE8B-PeriodicGroupRegularOrderFour/issues/2#issuecomment-7820520272
We use it inside a transporter to control conjugacy. -/
namespace OrderFourFusion

variable {G : Type*} [Group G]

private theorem shift (f : MulAut G) (ht : ∀ x : G, IsOfFinOrder x)
    (h : ∀ u : G, f u = u → u * u = 1 → u = 1)
    (x : G) (hx : f (f x) = x) :
    ∃ z : G, z ∈ Subgroup.zpowers (x⁻¹ * f x) ∧
      f z = z⁻¹ ∧ f (x * z) = x * z := by
  let t := x⁻¹ * f x
  have hi : f t = t⁻¹ := by simp only [t, map_mul, map_inv, hx, mul_inv_rev, inv_inv]
  have ho : Odd (orderOf t) := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k,hk⟩
    have hp := (ht t).orderOf_pos
    have hs : t ^ k * t ^ k = 1 := by rw [← pow_add, ← hk, pow_orderOf_eq_one]
    have he : f (t ^ k) = t ^ k := by
      rw [map_pow, hi, inv_pow]
      exact inv_eq_of_mul_eq_one_right hs
    have hd := Nat.le_of_dvd (show 0 < k by omega)
      (orderOf_dvd_iff_pow_eq_one.mpr (h _ he hs))
    omega
  obtain ⟨k,hk⟩ := ho
  have he : t ^ (k + 1) * t ^ k = 1 := by
    rw [← pow_add, show k + 1 + k = orderOf t by omega, pow_orderOf_eq_one]
  have hr : t ^ (k+1) = (t ^ k)⁻¹ := eq_inv_of_mul_eq_one_left he
  have hz : f (t ^ (k+1)) = (t ^ (k+1))⁻¹ := by rw [map_pow, hi, inv_pow]
  refine ⟨t ^ (k+1), Subgroup.pow_mem _ (Subgroup.mem_zpowers t) _, hz, ?_⟩
  rw [map_mul, hz, hr, inv_inv, ← hr, pow_succ']
  simp only [t, ← mul_assoc, mul_inv_cancel, one_mul]

variable (f : MulAut G) (ht : ∀ x : G, IsOfFinOrder x)
    (hf : ∀ u : G, f u = u → u = 1)

include ht hf in
private theorem flips {x : G} (hx : f (f x) = x) : f x = x⁻¹ := by
  obtain ⟨z, _, hi, hz⟩ := shift f ht (fun u h _ => hf u h) x hx
  have he : x = z⁻¹ := eq_inv_of_mul_eq_one_left (hf _ hz)
  rw [he, map_inv, hi]

include ht hf in
theorem fixed_conjugate (h4 : orderOf f = 4) {a b x : G}
    (ha : f (f a) = a) (hb : f (f b) = b) (he : x * a = b * x) : a = b := by
  let q := f * f
  have hq : q (q x) = x := by
    have hp : q * q = 1 := by
      dsimp [q]
      rw [← pow_two, ← pow_two, ← pow_mul, show 2 * 2 = orderOf f by omega, pow_orderOf_eq_one]
    change (q * q) x = x
    rw [hp]
    rfl
  have hfix (u : G) (hu : q u = u) (hs : u * u = 1) : u = 1 :=
    hf u ((flips f ht hf hu).trans (inv_eq_of_mul_eq_one_right hs))
  obtain ⟨z,hz,_,hu⟩ := shift q ht hfix x hq
  have he' : q x * a = b * q x := by
    simpa only [map_mul, show q a = a from ha, show q b = b from hb] using congrArg q he
  have hc : Commute (x⁻¹ * q x) a := by
    change x⁻¹ * q x * a = a * (x⁻¹ * q x)
    apply mul_left_cancel (a := x)
    simp only [← mul_assoc, mul_inv_cancel, one_mul, he, he', mul_inv_cancel_right]
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hz' : z * a = a * z := hk ▸ (hc.zpow_left k).eq
  have hab : (x*z)*a = b*(x*z) := by
    rw [mul_assoc, hz', ← mul_assoc, he, mul_assoc]
  have hf' : f (f ((x*z)*a)) = (x*z)*a := by
    rw [map_mul, map_mul, ha, show f (f (x*z)) = x*z from hu]
  have hh := flips f ht hf hf'
  rw [map_mul, flips f ht hf hu, flips f ht hf ha, mul_inv_rev] at hh
  have hcomm : a * (x*z) = (x*z) * a := by
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv hh
  exact mul_right_cancel (hcomm.trans hab)

include ht hf in
theorem normalizer_centralizes (h4 : orderOf f = 4)
    (D : Subgroup G) (hd : ∀ d ∈ D, f (f d) = d)
    (x : G) (hx : ∀ d ∈ D, x * d * x⁻¹ ∈ D) :
    ∀ d ∈ D, Commute x d := by
  intro d he
  have hh := fixed_conjugate f ht hf h4 (x := x) (hd d he) (hd _ (hx d he))
    (by group)
  exact show x * d = d * x from (by
    calc
      x * d = x * d * x⁻¹ * x := by group
      _ = d * x := congrArg (· * x) hh.symm)

#print axioms fixed_conjugate
#print axioms normalizer_centralizes
end OrderFourFusion
