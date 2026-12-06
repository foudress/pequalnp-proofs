import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29499

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [3, 13], [4, 14], [5, 6], [6, 15], [7, 16], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [3, 4], [4, 5], [6, 7], [7, 8], [8, 9, 18], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 8 && b.testBit 15 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [0, 9, 1, 10, 2, 11, 3, 12, 4, 0, 0, 13, 14, 5, 15, 12, 6, 12, 12, 16]), (12, [17, 0, 0, 18, 19, 20, 21, 22, 17, 22, 17, 23, 0, 24, 25, 22, 26, 27, 28, 29]), (13, [30, 30, 30, 0, 0, 31, 32, 33, 30, 33, 30, 30, 34, 0, 35, 33, 36, 37, 38, 39]), (4, [40, 40, 40, 40, 0, 0, 0, 41, 40, 41, 40, 40, 42, 43, 44, 41, 45, 46, 47, 48]), (18, [49, 50, 51, 52, 53, 54, 55, 55, 0, 0, 56, 57, 58, 59, 60, 55, 55, 55, 0, 61]), (2, [62, 63, 0, 0, 64, 65, 66, 67, 62, 67, 62, 62, 68, 0, 69, 67, 70, 71, 72, 73]), (4, [40, 40, 40, 40, 0, 0, 0, 41, 40, 41, 40, 40, 42, 43, 44, 41, 7, 46, 47, 48]), (6, [74, 75, 76, 77, 78, 79, 0, 0, 80, 8, 81, 82, 83, 84, 85, 86, 0, 87, 88, 89]), (18, [90, 91, 92, 93, 94, 95, 96, 96, 0, 0, 97, 98, 99, 100, 101, 96, 102, 96, 0, 103])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(77141, 443050), (77143, 443048), (68959, 426656), (68991, 426624), (79189, 445098), (77141, 447146), (68959, 443040), (77141, 967338), (5377, 516860), (599382, 449193), (73041, 451244), (591198, 432801), (73025, 451260), (591230, 432769), (7425, 516860), (81233, 443052), (591198, 449185), (72961, 451324), (138497, 385788), (269569, 254716), (531713, 516860), (11527, 492272), (591194, 440997), (77127, 426672), (591226, 440965), (15623, 492272), (591194, 457381), (77063, 426736), (142599, 361200), (273671, 230128), (535815, 492272), (3359, 492224)]
private def lf_1 : List (Nat × Nat) := [(607594, 440981), (7455, 492224), (11551, 492224), (19743, 492224), (68895, 426688), (134431, 361152), (265503, 230080), (527647, 492224), (768, 522495), (768, 516350), (768, 516348), (768, 508152), (768, 491760), (768, 491744), (768, 491712), (768, 1047807), (768, 522494), (768, 520446), (768, 516344), (768, 508144), (768, 1046783), (3333, 516856), (3335, 516856), (68951, 451240), (591194, 432805), (68935, 451256), (591226, 432773), (7431, 516856), (591194, 449189), (68871, 451320), (134407, 385784), (265479, 254712)]
private def lf_2 : List (Nat × Nat) := [(527623, 516856), (66304, 63615), (66304, 57470), (66304, 57468), (66304, 49272), (66304, 32880), (66304, 32864), (3423, 492160), (66304, 588927), (66304, 63614), (66304, 61566), (66304, 57464), (66304, 49264), (66304, 32832), (134527, 361088), (265599, 230016), (66304, 587903), (66304, 456959), (66304, 450814), (66304, 450812), (66304, 442616), (66304, 426224), (66304, 426208), (66304, 426176), (66304, 982271), (66304, 456958), (66304, 454910), (66304, 450808), (66304, 442608), (2911, 491648), (66304, 981247)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_29499

theorem PEqualNP.Outside.L_lib_29499 : let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 14], [5, 6], [6, 15], [7, 16], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [3, 4], [4, 5], [6, 7], [7, 8], [8, 9, 18], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29499.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
