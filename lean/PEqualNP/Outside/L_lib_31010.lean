import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31010

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [17, 18], [6, 7], [22, 23], [26, 27], [29, 30], [31, 32], [0, 33], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6, 18, 19], [5, 6, 19, 20], [5, 6, 20, 21], [5, 6, 21], [5, 6], [7, 8, 23, 24], [7, 8, 24, 25], [7, 8, 25], [7, 8], [8, 9, 27, 28], [8, 9, 28], [8, 9], [9, 10, 30], [9, 10], [0, 10, 32], [0, 10], [0, 1]]

def dom0 : List Nat := [17179863038, 17179860985, 17179820027, 17179803623, 17179475951, 17179868959, 17167286207, 16978542463, 15569256191, 10737417727, 8589933566, 4102, 17179865081, 17179860979, 32792, 17179836391, 17179803599, 786528, 1572960, 3145824, 2097248, 17177771935, 25166208, 50332032, 33554816, 17146314367, 402653952, 268436224, 16911432959, 1073743360, 16106125823, 4294968321, 12884900862, 8589934588]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 34, ∃ w < 34, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 34) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 34).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 13 && b.testBit 17 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 34) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 34 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 34 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 13 < 34) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 17 < 34) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 9131271514, 8048597669, 0, 0), (0, 9668142426, 7511726757, 0, 0), (0, 9135465818, 8044403365, 0, 0), (0, 9131320670, 8048548513, 0, 0), (0, 9668191582, 7511677601, 0, 0), (0, 9135514974, 8044354209, 0, 0), (0, 14965073222, 2214795961, 0, 0), (0, 14965056838, 2214812345, 0, 0), (0, 14965040470, 2214828713, 0, 0), (0, 8048720553, 9131148630, 0, 0), (0, 40966, 17179828217, 0, 0), (0, 2214914749, 14964888898, 0, 0), (0, 2214916797, 14964886850, 0, 0), (0, 4362398397, 12817405250, 0, 0), (0, 2282023613, 14897780034, 0, 0), (0, 8048736941, 9131132242, 0, 0), (0, 8048474797, 9131394386, 0, 0), (0, 8048720557, 9131148626, 0, 0), (0, 8048442029, 9131427154, 0, 0), (0, 9131320670, 8048542369, 0, 0), (0, 9668191582, 7511671457, 0, 0), (0, 9135514974, 8044348065, 0, 0), (0, 14965079366, 2214789817, 0, 0), (0, 14965062982, 2214806201, 0, 0), (0, 14965046614, 2214822569, 0, 0), (0, 8048714409, 9131148630, 0, 0), (0, 2214914749, 14964888896, 0, 0), (0, 4362398397, 12817405248, 0, 0), (0, 2282023613, 14897780032, 0, 0), (0, 14965077332, 2214791851, 0, 0), (0, 14965075284, 2214793899, 0, 0), (0, 2214914749, 6374950208, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4362398397, 4227466560, 0, 0), (0, 2282023613, 6307841344, 0, 0), (0, 6375142740, 2214791851, 0, 0), (0, 6375140692, 2214793899, 0, 0), (0, 6509883069, 2079981888, 0, 0), (0, 6576991933, 2012873024, 0, 0), (0, 2080174420, 6509760171, 0, 0), (0, 2080172372, 6509762219, 0, 0), (0, 6375143767, 10804725416, 0, 0), (0, 4227660119, 12952209064, 0, 0), (0, 4362461886, 12817407297, 0, 0), (0, 6509945534, 10669923649, 0, 0), (0, 6509947582, 10669921601, 0, 0), (0, 6510469822, 10669399361, 0, 0), (0, 6510994110, 10668875073, 0, 0), (0, 6512042686, 10667826497, 0, 0), (0, 6514139838, 10665729345, 0, 0), (0, 6518334142, 10661535041, 0, 0), (0, 6526722750, 10653146433, 0, 0), (0, 6543499966, 10636369217, 0, 0), (0, 6644163262, 10535705921, 0, 0), (0, 6778380990, 10401488193, 0, 0), (0, 7046816446, 10133052737, 0, 0), (0, 7583687358, 9596181825, 0, 0), (0, 9131320671, 8048542368, 0, 0), (0, 2080177495, 15099691688, 0, 0), (0, 16638653098, 541216085, 0, 0), (0, 11811224583, 4903273440, 0, 0), (0, 67494590, 17112374593, 0, 0), (0, 67496638, 17112372545, 0, 0), (0, 68018878, 17111850305, 0, 0), (0, 68543166, 17111326017, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 69591742, 17110277441, 0, 0), (0, 71688894, 17108180289, 0, 0), (0, 75883198, 17103985985, 0, 0), (0, 84271806, 17095597377, 0, 0), (0, 101049022, 17078820161, 0, 0), (0, 201712318, 16978156865, 0, 0), (0, 335930046, 16843939137, 0, 0), (0, 604365502, 16575503681, 0, 0), (0, 1141236414, 16038632769, 0, 0), (0, 9131320671, 1606091424, 0, 0), (0, 8522628439, 8657240744, 0, 0), (0, 10196202154, 541216085, 0, 0), (0, 335929534, 16843939649, 0, 0), (0, 470147262, 16709721921, 0, 0), (0, 470149310, 16709719873, 0, 0), (0, 9060089023, 8119780160, 0, 0), (0, 470671550, 16709197633, 0, 0), (0, 471195838, 16708673345, 0, 0), (0, 472244414, 16707624769, 0, 0), (0, 474341566, 16705527617, 0, 0), (0, 478535870, 16701333313, 0, 0), (0, 486924478, 16692944705, 0, 0), (0, 503701694, 16676167489, 0, 0), (0, 9596959935, 7582909248, 0, 0), (0, 10133830847, 7046038336, 0, 0), (0, 11207572671, 5972296512, 0, 0), (0, 10205063007, 532349088, 0, 0), (0, 14491169962, 2688699221, 0, 0), (0, 16836001543, 339869920, 0, 0), (0, 6509883069, 469369152, 0, 0), (0, 2214914749, 4764336448, 0, 0), (0, 6576991933, 402260288, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 469561684, 6509760171, 0, 0), (0, 469559636, 6509762219, 0, 0), (0, 4764531031, 10804725416, 0, 0), (0, 2617047383, 12952209064, 0, 0), (0, 385214, 17179483969, 0, 0), (0, 387262, 17179481921, 0, 0), (0, 8590326975, 8589542208, 0, 0), (0, 909502, 17178959681, 0, 0), (0, 1433790, 17178435393, 0, 0), (0, 2482366, 17177386817, 0, 0), (0, 4579518, 17175289665, 0, 0), (0, 8773822, 17171095361, 0, 0), (0, 17162430, 17162706753, 0, 0), (0, 33939646, 17145929537, 0, 0), (0, 9127197887, 8052671296, 0, 0), (0, 9664068799, 7515800384, 0, 0), (0, 10737810623, 6442058560, 0, 0), (0, 10205063007, 62587040, 0, 0), (0, 14021407914, 2688699221, 0, 0), (0, 3825592254, 469368896, 0, 0), (0, 3892701118, 402260032, 0, 0), (0, 469561428, 3825405867, 0, 0), (0, 469559380, 3825407915, 0, 0), (0, 4764530775, 12415338408, 0, 0), (0, 2617047127, 14562822056, 0, 0), (0, 385086, 17179484097, 0, 0), (0, 387134, 17179482049, 0, 0), (0, 8590326847, 8589542336, 0, 0), (0, 909374, 17178959809, 0, 0), (0, 1433662, 17178435521, 0, 0), (0, 2482238, 17177386945, 0, 0), (0, 16643391295, 536477888, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 16647585599, 532283584, 0, 0), (0, 16651779903, 528089280, 0, 0), (0, 16660168511, 519700672, 0, 0), (0, 16676945727, 502923456, 0, 0), (0, 16710500159, 469369024, 0, 0), (0, 16777609023, 402260160, 0, 0), (0, 9399756767, 3866656, 0, 0), (0, 14960932138, 2218937045, 0, 0), (2, 5, 3866656, 134, 135), (2, 5, 16777609023, 133, 136), (2, 5, 16710500159, 132, 137), (2, 5, 16676945727, 131, 138), (2, 5, 16660168511, 130, 139), (2, 5, 16651779903, 129, 140), (2, 5, 16647585599, 128, 141), (2, 5, 16643391295, 127, 142), (2, 5, 2482238, 126, 143), (2, 5, 1433662, 125, 144), (2, 5, 909374, 124, 145), (2, 5, 8590326847, 123, 146), (2, 5, 387134, 122, 147), (2, 5, 385086, 121, 148), (2, 25, 2617047127, 120, 149), (2, 25, 4764530775, 119, 150), (2, 25, 469559380, 118, 151), (2, 25, 469561428, 117, 152), (2, 25, 402260032, 116, 153), (2, 25, 469368896, 115, 154), (2, 7, 14021407914, 114, 155), (2, 7, 62587040, 113, 156), (2, 7, 10737810623, 112, 157), (2, 7, 9664068799, 111, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 9127197887, 110, 159), (2, 7, 33939646, 109, 160), (2, 7, 17162430, 108, 161), (2, 7, 8773822, 107, 162), (2, 7, 4579518, 106, 163), (2, 7, 2482366, 105, 164), (2, 7, 1433790, 104, 165), (2, 7, 909502, 103, 166), (2, 7, 8590326975, 102, 167), (2, 7, 387262, 101, 168), (2, 7, 385214, 100, 169), (2, 8, 2617047383, 99, 170), (2, 8, 4764531031, 98, 171), (2, 8, 469559636, 97, 172), (2, 8, 469561684, 96, 173), (2, 8, 402260288, 95, 174), (2, 8, 4764336448, 94, 175), (2, 8, 469369152, 93, 176), (2, 15, 16836001543, 92, 177), (2, 28, 14491169962, 91, 178), (2, 28, 532349088, 90, 179), (2, 28, 11207572671, 89, 180), (2, 28, 10133830847, 88, 181), (2, 28, 9596959935, 87, 182), (2, 28, 503701694, 86, 183), (2, 28, 486924478, 85, 184), (2, 28, 478535870, 84, 185), (2, 28, 474341566, 83, 186), (2, 28, 472244414, 82, 187), (2, 28, 471195838, 81, 188), (2, 28, 470671550, 80, 189), (2, 28, 9060089023, 79, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 28, 470149310, 78, 191), (2, 28, 470147262, 77, 192), (2, 28, 335929534, 76, 193), (2, 9, 10196202154, 75, 194), (2, 9, 8657240744, 74, 195), (2, 9, 1606091424, 73, 196), (2, 9, 1141236414, 72, 197), (2, 9, 604365502, 71, 198), (2, 9, 335930046, 70, 199), (2, 9, 201712318, 69, 200), (2, 9, 101049022, 68, 201), (2, 9, 84271806, 67, 202), (2, 9, 75883198, 66, 203), (2, 9, 71688894, 65, 204), (2, 9, 69591742, 64, 205), (2, 9, 68543166, 63, 206), (2, 9, 68018878, 62, 207), (2, 9, 67496638, 61, 208), (2, 9, 67494590, 60, 209), (2, 15, 11811224583, 59, 210), (2, 32, 16638653098, 58, 211), (2, 32, 15099691688, 57, 212), (2, 32, 8048542368, 56, 213), (2, 32, 7583687358, 55, 214), (2, 32, 7046816446, 54, 215), (2, 32, 6778380990, 53, 216), (2, 32, 6644163262, 52, 217), (2, 32, 6543499966, 51, 218), (2, 32, 6526722750, 50, 219), (2, 32, 6518334142, 49, 220), (2, 32, 6514139838, 48, 221), (2, 32, 6512042686, 47, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 32, 6510994110, 46, 223), (2, 32, 6510469822, 45, 224), (2, 32, 6509947582, 44, 225), (2, 32, 6509945534, 43, 226), (2, 32, 4362461886, 42, 227), (2, 30, 4227660119, 41, 228), (2, 30, 6375143767, 40, 229), (2, 30, 2080172372, 39, 230), (2, 30, 2080174420, 38, 231), (2, 30, 2012873024, 37, 232), (2, 30, 2079981888, 36, 233), (2, 10, 6375140692, 35, 234), (2, 10, 6375142740, 34, 235), (2, 10, 6307841344, 33, 236), (2, 10, 4227466560, 32, 237), (2, 10, 6374950208, 31, 238), (2, 33, 14965075284, 30, 239), (2, 33, 14965077332, 29, 240), (2, 33, 14897780032, 28, 241), (2, 33, 12817405248, 27, 242), (2, 33, 14964888896, 26, 243), (2, 0, 8048714409, 25, 244), (2, 0, 2214822569, 24, 245), (2, 0, 2214806201, 23, 246), (2, 0, 2214789817, 22, 247), (2, 0, 8044348065, 21, 248), (2, 0, 7511671457, 20, 249), (2, 0, 8048542369, 19, 250), (2, 1, 9131427154, 18, 251), (2, 1, 9131148626, 17, 252), (2, 1, 9131394386, 16, 253), (2, 1, 9131132242, 15, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 14897780034, 14, 255), (2, 1, 12817405250, 13, 256), (2, 1, 14964886850, 12, 257), (2, 1, 14964888898, 11, 258), (2, 15, 40966, 10, 259), (2, 12, 8048720553, 9, 260), (2, 12, 2214828713, 8, 261), (2, 12, 2214812345, 7, 262), (2, 12, 2214795961, 6, 263), (2, 12, 8044354209, 5, 264), (2, 12, 7511677601, 4, 265), (2, 12, 8048548513, 3, 266), (2, 15, 8044403365, 2, 267), (2, 15, 7511726757, 1, 268), (2, 15, 8048597669, 0, 269)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 34) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 34) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 34
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 34) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 34).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 34).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 34).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 34) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 34, (∀ w ∈ m x, w < 34 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 137 270 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 34, (∀ w ∈ m v, w < 34 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 34, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 137 270 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31010

theorem PEqualNP.Outside.L_lib_31010 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [17, 18], [6, 7], [22, 23], [26, 27], [29, 30], [31, 32], [0, 33], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6, 18, 19], [5, 6, 19, 20], [5, 6, 20, 21], [5, 6, 21], [5, 6], [7, 8, 23, 24], [7, 8, 24, 25], [7, 8, 25], [7, 8], [8, 9, 27, 28], [8, 9, 28], [8, 9], [9, 10, 30], [9, 10], [0, 10, 32], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 34 →
  (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31010.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
