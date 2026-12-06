import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31110

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 4], [2, 10], [11, 12], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [0, 2], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 34, 35], [1, 35, 36], [0, 36, 37], [1, 37, 38], [0, 38, 39], [0, 1, 39], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 24 ∧ q 0 = 27 ∧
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
  a.testBit 24 && b.testBit 27 && closed g a && closed g b &&
    (List.range 40).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 24 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 27 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [3, 0, 0, 3, 3, 3, 3, 3, 3, 0, 4, 5, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (10, [0, 20, 0, 21, 22, 23, 24, 25, 26, 27, 0, 2, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 20, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54]), (2, [55, 56, 0, 57, 58, 59, 60, 61, 62, 55, 63, 0, 0, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 56, 75, 76, 55, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(16781318, 1099377411065), (16781318, 1099377412089), (16781318, 1099494845433), (16781318, 1099494843385), (16781318, 1099494835193), (16781318, 1099494818809), (16781318, 1099494786041), (16781318, 1099494720505), (16781318, 1099494589433), (16781318, 1099494327289), (16781318, 1099493803001), (16781318, 1099492754425), (16781318, 1099490657273), (16781318, 1099486462969), (50332409, 1099385797638), (16781318, 1099478074361), (16781318, 1099444519929), (16778242, 1099494849533), (16778250, 1099494849525), (16778578, 1099494849197), (16778274, 1099494849501), (16778434, 1099494848541), (16778370, 1099494849405), (16778498, 1099494849277), (16778754, 1099494849021), (16782338, 1099494845437), (16802818, 1099377413117), (16794626, 1099494833149), (16876546, 1099377425405), (16843778, 1099494783997), (17171458, 1099377474557), (17040386, 1099494587389)]
private def lf_1 : List (Nat × Nat) := [(18351106, 1099377671165), (17826818, 1099493800957), (23069698, 1099378457597), (20972546, 1099490655229), (25166850, 1099381603325), (117441538, 1099394186237), (83887106, 1099427740669), (50333725, 1099377411074), (285213698, 1099226414077), (1627390978, 251657213), (1090520066, 1098421107709), (6459229186, 1056963581), (4311745538, 1095199882237), (25786582018, 4278189053), (17196647426, 1082314980349), (103095993346, 17163090941), (68736254978, 1030775372797), (412333638658, 68702698493), (274894685186, 824616942589), (549772592130, 549739035645), (16784386, 1099377411069), (16777222, 1099494847481), (16777230, 1099494847473), (16777238, 1099494847465), (16777254, 1099494847449), (16777286, 1099494847417), (16777350, 1099494847353), (16777478, 1099494847225), (16778246, 1099494847481), (16784386, 1099494843389), (16793606, 1099494831097), (16875526, 1099377423353)]
private def lf_2 : List (Nat × Nat) := [(16842758, 1099494781945), (17170438, 1099377472505), (17039366, 1099494585337), (18350086, 1099377669113), (17825798, 1099493798905), (23068678, 1099378455545), (20971526, 1099490653177), (25165830, 1099381601273), (117440518, 1099394184185), (83886086, 1099427738617), (285212678, 1099226412025), (1627389958, 251655161), (1090519046, 1098421105657), (6459228166, 1056961529), (4311744518, 1095199880185), (25786580998, 4278187001), (17196646406, 1082314978297), (103095992326, 17163088889), (68736253958, 1030775370745), (412333637638, 68702696441), (274894684166, 824616940537), (549772591110, 549739033593)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 3 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (40, [])
      decide (v < 40 ∧ (g v).length < 3) && (List.range 40).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 3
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 40, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31110

theorem PEqualNP.Outside.L_lib_31110 : let N : List (List ℕ) := [[3, 4], [2, 10], [11, 12], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [0, 2], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 34, 35], [1, 35, 36], [0, 36, 37], [1, 37, 38], [0, 38, 39], [0, 1, 39], [0, 1]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 24 ∧ q 0 = 27 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31110.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
