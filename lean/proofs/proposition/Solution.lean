import Target

open PowerSeries Finset

noncomputable def sh (A : PowerSeries ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => coeff n A

lemma shRec (A : PowerSeries ℤ) (h : A = (1-X)^3 * A.subst (X^2)) (m : ℕ) :
    sh A (2*m+1) = sh A (m+1) + 3 * sh A m ∧
    sh A (2*m+2) = -3 * sh A (m+1) - sh A m := by
  let B := A.subst (X^2 : PowerSeries ℤ)
  have t : A = B - 3 * (X^1 * B) + 3 * (X^2 * B) - X^3 * B := by
    calc
      A = (1-X)^3 * B := h
      _ = _ := by ring
  have step (k : ℕ) := congrArg (coeff k) t
  simp only [map_sub,map_add,show (3 : PowerSeries ℤ) = C 3 by simp,
    coeff_C_mul,coeff_X_pow_mul',B,coeff_subst_X_pow (by decide : 2 ≠ 0),
    Algebra.algebraMap_self_apply] at step
  constructor
  · rw [sh,step (2*m)]
    cases m with
    | zero => simp [sh]
    | succ m =>
      split_ifs <;> try omega
      all_goals
        simp only [sh,show 2*(m+1)/2 = m+1 by omega,
          show (2*(m+1)-2)/2 = m by omega]
        ring
  · rw [sh,step (2*m+1)]
    cases m with
    | zero => simp [sh]
    | succ m =>
      split_ifs <;> try omega
      all_goals
        simp only [sh,show (2*(m+1)+1-1)/2 = m+1 by omega,
          show (2*(m+1)+1-3)/2 = m by omega]
        ring

lemma fourRec (A : PowerSeries ℤ) (h : A = (1-X)^3 * A.subst (X^2)) (m : ℕ) :
    sh A (4*m) = 8 * sh A m ∧ sh A (4*m+3) = 8 * sh A m := by
  constructor
  · cases m with
    | zero => simp [sh]
    | succ m =>
      rw [show 4*(m+1) = 2*(2*m+1)+2 by omega,(shRec A h _).2,
        show 2*m+1+1 = 2*m+2 by omega,(shRec A h m).2,(shRec A h m).1]
      ring
  · rw [show 4*m+3 = 2*(2*m+1)+1 by omega,(shRec A h _).1,
      show 2*m+1+1 = 2*m+2 by omega,(shRec A h m).2,(shRec A h m).1]
    ring

lemma oddPair (A : PowerSeries ℤ) (h0 : constantCoeff A = 1)
    (h : A = (1-X)^3 * A.subst (X^2)) (m : ℕ) :
    sh A (4*m+1) % 2 = 1 ∧ sh A (4*m+2) % 2 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [show 4*m = 2*(2*m) by omega,(shRec A h _).1,(shRec A h _).2]
    by_cases z : m = 0
    · subst m
      simp [sh,h0]
    have small := ih (m/2) (by omega)
    have f := fourRec A h (m/2)
    by_cases e : m%2 = 0
    · rw [show 2*m = 4*(m/2) by omega]
      omega
    · rw [show 2*m = 4*(m/2)+2 by omega,show 4*(m/2)+2+1 = 4*(m/2)+3 by omega,f.2]
      omega

def weight (S : Finset ℕ) := 3 * ∑ j ∈ S, (4 : ℕ)^j

lemma shiftWeight (S : Finset ℕ) :
    weight (S.image Nat.succ) = 4 * weight S := by
  unfold weight
  rw [sum_image (fun _ _ _ _ e => Nat.succ.inj e)]
  simp_rw [pow_succ]
  rw [← sum_mul]
  ring

lemma addWeight (S : Finset ℕ) :
    weight (insert 0 (S.image Nat.succ)) = 4 * weight S + 3 := by
  rw [← shiftWeight]
  unfold weight
  rw [sum_insert (by simp),pow_zero]
  ring

lemma splitWeight (S : Finset ℕ) :
    ∃ T, weight S = 4 * weight T ∨ weight S = 4 * weight T + 3 := by
  let T := (S.erase 0).image Nat.pred
  have eq : T.image Nat.succ = S.erase 0 := by
    ext x
    simp only [T,mem_image,mem_erase]
    constructor
    · rintro ⟨u,⟨v,⟨hv,s⟩,rfl⟩,rfl⟩
      rw [Nat.succ_pred_eq_of_ne_zero hv]
      exact ⟨hv,s⟩
    · rintro ⟨hx,s⟩
      exact ⟨x.pred,⟨x,⟨hx,s⟩,rfl⟩,Nat.succ_pred_eq_of_ne_zero hx⟩
  refine ⟨T,?_⟩
  by_cases h : 0 ∈ S
  · right
    simpa only [eq,insert_erase h] using addWeight T
  · left
    simpa only [eq,erase_eq_of_notMem h] using shiftWeight T

lemma zeros (A : PowerSeries ℤ) (h0 : constantCoeff A = 1)
    (h : A = (1-X)^3 * A.subst (X^2)) (n : ℕ) :
    sh A n = 0 ↔ ∃ S, n = weight S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      exact ⟨fun _ => ⟨∅,by simp [weight]⟩,fun _ => rfl⟩
    constructor
    · intro e
      let m := n/4
      have sm := ih m (by unfold m; omega)
      have row := fourRec A h m
      have odd := oddPair A h0 h m
      have cases4 : n = 4*m ∨ n = 4*m+1 ∨ n = 4*m+2 ∨ n = 4*m+3 := by unfold m; omega
      rcases cases4 with eq | eq | eq | eq
      · rw [eq,row.1] at e
        obtain ⟨S,s⟩ := sm.mp (by omega)
        exact ⟨_,eq.trans (by rw [s,← shiftWeight])⟩
      · rw [eq] at e
        omega
      · rw [eq] at e
        omega
      · rw [eq,row.2] at e
        obtain ⟨S,s⟩ := sm.mp (by omega)
        exact ⟨_,eq.trans (by rw [s,← addWeight])⟩
    · rintro ⟨S,s⟩
      obtain ⟨T,t⟩ := splitWeight S
      have p := (ih (weight T) (by omega)).mpr ⟨T,rfl⟩
      rcases t with t | t
      · rw [s,t,(fourRec A h _).1,p,mul_zero]
      · rw [s,t,(fourRec A h _).2,p,mul_zero]

theorem wishpool_solution : wishpool_target_prop := by
  intro A h0 h n
  change sh A (n+1) = 0 ↔ _
  rw [zeros A h0 h]
  constructor
  · rintro ⟨S,s⟩
    refine ⟨S,?_,s⟩
    by_contra! e
    simp [e,weight] at s
  · rintro ⟨S,_,s⟩
    exact ⟨S,s⟩
