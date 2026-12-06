import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31307

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2, 3], [0, 2, 7], [0, 1, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 39], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 28 ∧ q 0 = 29 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 40).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 40) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 40) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 40 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 40 ∧ st.testBit v = true}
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
  a.testBit 28 && b.testBit 29 && closed g a && closed g b &&
    (List.range 40).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 28 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 29 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [4, 0, 0, 4, 4, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 4, 1, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]), (9, [0, 36, 0, 37, 38, 39, 40, 36, 36, 0, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 2, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]), (28, [0, 59, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 0, 0, 3, 85, 86, 87, 88, 89, 90, 91, 92, 93]), (39, [0, 0, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(268435577, 1099243192198), (268435961, 1099243191302), (268435833, 1099243191430), (268436089, 1099243191430), (268436601, 1098974757766), (268441721, 1098974757766), (268439673, 1098974760838), (268460153, 1098974760838), (268451961, 1098974773126), (268533881, 1098974773126), (268501113, 1098974822278), (268828793, 1098974822278), (268697721, 1098975018886), (270008441, 1098975018886), (269484153, 1098975805318), (274727033, 1098975805318), (272629881, 1098978951046), (293601401, 1098978951046), (285212793, 1098991533958), (369098873, 1098991533958), (335544441, 1099041865606), (402653305, 1099041865606), (1342177401, 805306246), (6710886521, 805306246), (4563402873, 4026531718), (26038239353, 4026531718), (17448304761, 16911433606), (103347650681, 16911433606), (68987912313, 68451041158), (412585295993, 68451041158), (275146342521, 274609471366), (550024249465, 274609471366)]
private def lf_1 : List (Nat × Nat) := [(268435461, 1098974757762), (268435461, 1098974757882), (268435461, 1098974757874), (268435461, 1098974757858), (268435461, 1098974757826), (268435461, 1099243192194), (268435461, 1099243191170), (268435461, 1099243189122), (268435461, 1099243185026), (268435461, 1099243176834), (268435461, 1099243160450), (268435461, 1099243127682), (268435461, 1099243062146), (268435461, 1099242931074), (268435461, 1099242668930), (268435461, 1099242144642), (268435461, 1099241096066), (268435461, 1099238998914), (268435461, 1099234804610), (268435461, 1099226416002), (268435461, 1099209638786), (268435461, 1099176084354), (268435461, 1099108975490), (268435462, 1098974756985), (268436362, 1099108973573), (536869908, 1098974757771), (268436386, 1099108973597), (268436418, 1099108973597), (268435590, 1098974756985), (268436224, 1099243191551), (268435968, 1099243191807), (268438534, 1098974756985)]
private def lf_2 : List (Nat × Nat) := [(268437510, 1098974756985), (268447750, 1098974756985), (268443654, 1098974756985), (268484614, 1098974756985), (268468230, 1098974756985), (268632070, 1098974756985), (268566534, 1098974756985), (269221894, 1098974756985), (268959750, 1098974756985), (271581190, 1098974756985), (270532614, 1098974756985), (281018374, 1098974756985), (276824070, 1098974756985), (318767110, 1098974756985), (301989894, 1098974756985), (469762048, 1099041865727), (402653184, 1099108974591), (2415919110, 1610612857), (13153337350, 1610612857), (8858370054, 8053063801), (51808043014, 8053063801), (34628173830, 33822867577), (206426865670, 33822867577), (137707388934, 136902082681), (824902156294, 136902082681), (550024249350, 549218943097), (1098974755844, 536871931), (268435459, 1098974756984), (268435459, 1098974756976), (268435459, 1098974756960), (268435459, 1098974756928), (1098974755972, 536871035)]
private def lf_3 : List (Nat × Nat) := [(1098706322176, 805305599), (1098706321920, 805305855), (1098974755840, 536871935), (1098974754816, 536872959), (1098974752768, 536875007), (1098974748672, 536879103), (1098974740480, 536887295), (1098974724096, 536903679), (1098974691328, 536936447), (1098974625792, 537001983), (1098974494720, 537133055), (1098974232576, 537395199), (1098973708288, 537919487), (1098972659712, 538968063), (1098970562560, 541065215), (1098966368256, 545259519), (1098957979648, 553648127), (1098941202432, 570425343), (1098907648000, 603979775), (1098840539136, 671088639), (1098706321408, 805306367), (268435459, 1098974756864)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 4 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (40, [])
      decide (v < 40 ∧ (g v).length < 3) && (List.range 40).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 4
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 40) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 40, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 40, w ≠ v → w ∉ g v →
      (∀ u < 40, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (40, []) = entry at hc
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
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 40, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31307

theorem PEqualNP.Outside.L_lib_31307 : let N : List (List ℕ) := [[1, 2, 3], [0, 2, 7], [0, 1, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 39], [0, 1]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 28 ∧ q 0 = 29 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31307.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
