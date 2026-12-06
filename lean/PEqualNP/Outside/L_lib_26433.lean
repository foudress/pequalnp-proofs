import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26433

def NN : List (List ℕ) := [[1, 5, 6], [2, 6], [3, 7], [4, 8], [0, 9], [1, 2], [2, 3], [3, 4], [0, 4], [0, 1]]
def preP : List ℕ := []
def cycP : List ℕ := [0, 6, 3, 8]
def preQ : List ℕ := []
def cycQ : List ℕ := [2, 7, 4, 9, 1]

def walk (pre cyc : List ℕ) (i : ℕ) : ℕ :=
  if i < pre.length then pre.getD i 0
  else cyc.getD ((i - pre.length) % cyc.length) 0

def stepOk (N : List (List ℕ)) (pre cyc : List ℕ) : Bool :=
  (0 < cyc.length) &&
  (List.range (pre.length + cyc.length)).all (fun i =>
    (N.getD (walk pre cyc i) []).contains (walk pre cyc (i + 1)))

def disjOk (p1 c1 p2 c2 : List ℕ) : Bool :=
  (List.range (p1.length + c1.length)).all (fun i =>
    (List.range (p2.length + c2.length)).all (fun j =>
      walk p1 c1 i != walk p2 c2 j))

private theorem walk_red (pre cyc : List ℕ) (hc : 0 < cyc.length) (i : ℕ) :
    ∃ k, k < pre.length + cyc.length ∧ walk pre cyc i = walk pre cyc k ∧
      walk pre cyc (i + 1) = walk pre cyc (k + 1) := by
  by_cases hi : i < pre.length
  · exact ⟨i, by omega, rfl, rfl⟩
  · refine ⟨pre.length + (i - pre.length) % cyc.length, by
      have := Nat.mod_lt (i - pre.length) hc; omega, ?_, ?_⟩
    · have h1 : ¬ (pre.length + (i - pre.length) % cyc.length < pre.length) := by omega
      have h2 : (pre.length + (i - pre.length) % cyc.length - pre.length) % cyc.length =
          (i - pre.length) % cyc.length := by
        rw [Nat.add_sub_cancel_left, Nat.mod_mod]
      simp only [walk, hi, h1, ↓reduceIte, h2]
    · have h1 : ¬ (i + 1 < pre.length) := by omega
      have h2 : ¬ (pre.length + (i - pre.length) % cyc.length + 1 < pre.length) := by omega
      have h3 : (i + 1 - pre.length) % cyc.length =
          (pre.length + (i - pre.length) % cyc.length + 1 - pre.length) % cyc.length := by
        have e1 : i + 1 - pre.length = (i - pre.length) + 1 := by omega
        have e2 : pre.length + (i - pre.length) % cyc.length + 1 - pre.length =
            (i - pre.length) % cyc.length + 1 := by omega
        rw [e1, e2]
        simp [Nat.add_mod]
      simp only [walk, h1, h2, ↓reduceIte, h3]

private theorem step_sound (N : List (List ℕ)) (pre cyc : List ℕ)
    (h : stepOk N pre cyc = true) (i : ℕ) :
    walk pre cyc (i + 1) ∈ N.getD (walk pre cyc i) [] := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.contains_iff_mem] at h
  obtain ⟨hc, hall⟩ := h
  obtain ⟨k, hk, h1, h2⟩ := walk_red pre cyc hc i
  rw [h1, h2]
  exact hall k hk

private theorem disj_sound (p1 c1 p2 c2 : List ℕ)
    (hc1 : 0 < c1.length) (hc2 : 0 < c2.length)
    (h : disjOk p1 c1 p2 c2 = true) (i j : ℕ) :
    walk p1 c1 i ≠ walk p2 c2 j := by
  simp only [disjOk, List.all_eq_true, List.mem_range, bne_iff_ne] at h
  obtain ⟨k1, hk1, e1, _⟩ := walk_red p1 c1 hc1 i
  obtain ⟨k2, hk2, e2, _⟩ := walk_red p2 c2 hc2 j
  rw [e1, e2]
  exact h k1 hk1 k2 hk2

private theorem p0_ok : walk preP cycP 0 = 0 := by decide
private theorem q0_ok : walk preQ cycQ 0 = 2 := by decide
private theorem p_ok : stepOk NN preP cycP = true := by decide
private theorem q_ok : stepOk NN preQ cycQ = true := by decide
private theorem d_ok : disjOk preP cycP preQ cycQ = true := by decide
private theorem cP_pos : 0 < cycP.length := by decide
private theorem cQ_pos : 0 < cycQ.length := by decide

end PEqualNP.Outside.L_lib_26433

theorem PEqualNP.Outside.L_lib_26433 : (
  let N : List (List ℕ) := [[1, 5, 6], [2, 6], [3, 7], [4, 8], [0, 9], [1, 2], [2, 3], [3, 4], [0, 4], [0, 1]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  refine ⟨PEqualNP.Outside.L_lib_26433.walk PEqualNP.Outside.L_lib_26433.preP PEqualNP.Outside.L_lib_26433.cycP, PEqualNP.Outside.L_lib_26433.walk PEqualNP.Outside.L_lib_26433.preQ PEqualNP.Outside.L_lib_26433.cycQ,
    PEqualNP.Outside.L_lib_26433.p0_ok, PEqualNP.Outside.L_lib_26433.q0_ok, ?_, ?_⟩
  · intro i
    exact ⟨PEqualNP.Outside.L_lib_26433.step_sound PEqualNP.Outside.L_lib_26433.NN PEqualNP.Outside.L_lib_26433.preP PEqualNP.Outside.L_lib_26433.cycP PEqualNP.Outside.L_lib_26433.p_ok i,
      PEqualNP.Outside.L_lib_26433.step_sound PEqualNP.Outside.L_lib_26433.NN PEqualNP.Outside.L_lib_26433.preQ PEqualNP.Outside.L_lib_26433.cycQ PEqualNP.Outside.L_lib_26433.q_ok i⟩
  · exact PEqualNP.Outside.L_lib_26433.disj_sound PEqualNP.Outside.L_lib_26433.preP PEqualNP.Outside.L_lib_26433.cycP PEqualNP.Outside.L_lib_26433.preQ PEqualNP.Outside.L_lib_26433.cycQ PEqualNP.Outside.L_lib_26433.cP_pos PEqualNP.Outside.L_lib_26433.cQ_pos PEqualNP.Outside.L_lib_26433.d_ok
