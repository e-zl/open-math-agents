import Mathlib
/-! Counting ordered residue triples with prescribed sum by trilinearity. -/
namespace SunTriple
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G]
def triple (f g h : G → ℝ) (n : G) : ℝ :=
  ∑ x, ∑ y, f x * g y * h (n-x-y)

lemma sub_first (a b g h : G → ℝ) (n : G) :
    triple (a-b) g h n = triple a g h n - triple b g h n := by
  simp [triple,sub_mul,sum_sub_distrib]
lemma sub_second (f a b h : G → ℝ) (n : G) :
    triple f (a-b) h n = triple f a h n - triple f b h n := by
  simp [triple,mul_sub,sub_mul,sum_sub_distrib]
lemma sub_third (f g a b : G → ℝ) (n : G) :
    triple f g (a-b) n = triple f g a n - triple f g b n := by
  simp [triple,mul_sub,sum_sub_distrib]

lemma reflected_sum (f : G → ℝ) (n : G) : ∑ x, f (n-x) = ∑ x, f x :=
  (Equiv.subLeft n).sum_comp f
lemma one_third (f g : G → ℝ) (n : G) :
    triple f g 1 n = (∑ x, f x)*(∑ x, g x) := by
  simp [triple,← mul_sum,← sum_mul]
lemma one_second (f h : G → ℝ) (n : G) :
    triple f 1 h n = (∑ x, f x)*(∑ x, h x) := by
  simp [triple,← mul_sum,reflected_sum,← sum_mul]
lemma one_first (g h : G → ℝ) (n : G) :
    triple 1 g h n = (∑ x, g x)*(∑ x, h x) := by
  unfold triple
  rw [sum_comm]
  simp only [Pi.one_apply,one_mul,← mul_sum,show ∀ x y : G, n-x-y=n-y-x by intros; abel,
    reflected_sum,← sum_mul]

theorem complement_count (f : G → ℝ) (n : G) :
    triple (1-f) (1-f) (1-f) n + triple f f f n =
      (Fintype.card G:ℝ)^2-3*Fintype.card G*(∑ x, f x)+3*(∑ x, f x)^2 := by
  simp only [sub_first,sub_second,sub_third,one_first,one_second,one_third,Pi.sub_apply,sum_sub_distrib,Pi.one_apply,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  ring
end SunTriple
