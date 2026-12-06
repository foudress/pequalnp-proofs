import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31248

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 26 ∧ q 0 = 30 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 32).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 32) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 32) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 32 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 32 ∧ st.testBit v = true}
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
  a.testBit 26 && b.testBit 30 && closed g a && closed g b &&
    (List.range 32).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 26 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 30 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [11, 0, 0, 11, 11, 11, 0, 12, 13, 14, 1, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 11, 29, 30, 31, 32, 32]), (9, [0, 33, 0, 2, 3, 34, 35, 33, 33, 0, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 33, 33]), (0, [0, 0, 56, 0, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 83]), (3, [84, 0, 85, 0, 0, 4, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 84, 106, 107, 108, 109, 109]), (4, [110, 111, 0, 110, 0, 0, 5, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 110, 131, 132, 133, 111, 111]), (5, [134, 0, 135, 134, 136, 0, 0, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 134, 156, 157, 158, 159, 159]), (9, [0, 33, 0, 7, 8, 160, 161, 33, 33, 0, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 33, 33]), (0, [0, 0, 162, 0, 57, 58, 59, 60, 61, 62, 163, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 83]), (3, [84, 0, 164, 0, 0, 9, 86, 87, 88, 89, 165, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 84, 106, 107, 108, 109, 109]), (4, [110, 111, 0, 110, 0, 0, 10, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 110, 131, 132, 133, 111, 111]), (5, [134, 0, 166, 134, 136, 0, 0, 137, 138, 139, 167, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 134, 156, 157, 158, 159, 159])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(67108985, 3288334214), (67109369, 3288333318), (67109241, 3288333446), (67109497, 3288333446), (67113081, 3221229446), (67133561, 3221229446), (67125369, 3221241734), (67207289, 3221241734), (67174521, 3221290886), (67502201, 3221290886), (67371129, 3221487494), (68681849, 3221487494), (68157561, 3222273926), (73400441, 3222273926), (71303289, 3225419654), (92274809, 3225419654), (83886201, 3238002566), (100663417, 3238002566), (469762169, 3288334214), (335544441, 3288334214), (201329670, 3758096505), (201329670, 3221225593), (67108893, 3221226370), (67108893, 3288334306), (67108893, 3288334274), (67108893, 3288334210), (67108893, 3288333186), (67108893, 3288331138), (67108893, 3288327042), (67108893, 3288318850), (67108893, 3288302466), (67108893, 3288269698)]
private def lf_1 : List (Nat × Nat) := [(67108893, 3288204162), (67108893, 3288073090), (67108893, 3287810946), (67108893, 3287286658), (67108893, 3286238082), (67108893, 3284140930), (67108893, 3279946626), (67108893, 3271558018), (67108893, 3254780802), (201327490, 3254779005), (67108893, 4160750466), (67108893, 4026532738), (67108893, 3758097282), (67108869, 3288334330), (67108885, 3221226378), (67108965, 3221226378), (67108933, 3221226426), (67109249, 3288333318), (67109121, 3288333446), (67109377, 3288333446), (67109889, 3221226490), (67115009, 3221226490), (67112961, 3221229566), (67133441, 3221229566), (67125249, 3221241854), (67207169, 3221241854), (67174401, 3221291006), (67502081, 3221291006), (67371009, 3221487614), (68681729, 3221487614), (68157441, 3222274046), (73400321, 3222274046)]
private def lf_2 : List (Nat × Nat) := [(71303169, 3225419774), (92274689, 3225419774), (83886081, 3238002686), (100663297, 3238002686), (67108865, 3288334334), (469762049, 3288334334), (335544321, 3288334334), (201329670, 3758096385), (201329670, 3221225473), (67108873, 3288334326), (67108877, 3288334322), (67108941, 3221226418), (67109257, 3288333318), (67109129, 3288333446), (67109385, 3288333446), (67109897, 3221226482), (67115017, 3221226482), (67112969, 3221229558), (67133449, 3221229558), (67125257, 3221241846), (67207177, 3221241846), (67174409, 3221290998), (67502089, 3221290998), (67371017, 3221487606), (68681737, 3221487606), (68157449, 3222274038), (73400329, 3222274038), (71303177, 3225419766), (92274697, 3225419766), (83886089, 3238002678), (100663305, 3238002678), (469762057, 3288334326)]
private def lf_3 : List (Nat × Nat) := [(335544329, 3288334326), (201329670, 3758096393), (201329670, 3221225481), (67108889, 3288334214), (67108973, 3221226386), (67109273, 3288333318), (67109145, 3288333446), (67109401, 3288333446), (67108973, 3288334226), (67108973, 3288333202), (67112985, 3221229446), (67133465, 3221229446), (67125273, 3221241734), (67207193, 3221241734), (67174425, 3221290886), (67502105, 3221290886), (67371033, 3221487494), (68681753, 3221487494), (68157465, 3222273926), (73400345, 3222273926), (71303193, 3225419654), (92274713, 3225419654), (83886105, 3238002566), (100663321, 3238002566), (469762073, 3288334214), (335544345, 3288334214), (67108973, 3758097298), (67108905, 3288334294), (67108909, 3288334290), (67108921, 3288334214), (67109305, 3288333318), (67109177, 3288333446)]
private def lf_4 : List (Nat × Nat) := [(67109433, 3288333446), (67109929, 3221226450), (67115049, 3221226450), (67113017, 3221229446), (67133497, 3221229446), (67125305, 3221241734), (67207225, 3221241734), (67174457, 3221290886), (67502137, 3221290886), (67371065, 3221487494), (68681785, 3221487494), (68157497, 3222273926), (73400377, 3222273926), (71303225, 3225419654), (92274745, 3225419654), (83886137, 3238002566), (100663353, 3238002566), (469762105, 3288334214), (335544377, 3288334214), (201329670, 3758096441), (201329670, 3221225529), (67108893, 3288333282), (67108893, 3288333250), (67108869, 3288333306), (67109889, 3288333306), (67108877, 3288333298), (67109897, 3288333298), (67108909, 3288333266), (67109929, 3288333266)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (32, [])
      decide (v < 32 ∧ (g v).length < 3) && (List.range 32).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 32) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 32, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 32, w ≠ v → w ∉ g v →
      (∀ u < 32, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (32, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31248

theorem PEqualNP.Outside.L_lib_31248 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 26 ∧ q 0 = 30 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31248.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
