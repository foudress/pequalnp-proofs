import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30828

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [10, 11, 12, 13], [3, 14], [15, 16, 17], [18, 19, 20, 21, 32], [22, 23], [24, 25, 26, 27], [28, 29, 30], [0, 31], [1, 2], [2, 3, 11, 12, 13], [2, 3, 12, 13], [2, 3, 13], [2, 3], [3, 4], [4, 5, 16, 17], [4, 5, 17], [4, 5], [5, 6, 19, 20, 21, 32], [5, 6, 20, 21], [5, 6, 21], [5, 6], [6, 7, 23], [6, 7], [7, 8, 25, 26, 27], [7, 8, 26, 27], [7, 8, 27], [7, 8], [0, 8, 29, 30], [0, 8, 30], [0, 8], [0, 1], [5, 6, 20, 21]]

def dom0 : List Nat := [8589934076, 15360, 8589918195, 229376, 4298899456, 8577351647, 251658240, 1879048192, 6442450686, 8589934073, 14348, 12300, 8204, 8589926387, 8589918183, 196656, 131120, 8589803471, 4298637408, 3145824, 2097248, 8587837343, 8388800, 8581545791, 234881408, 201326976, 134218112, 8455716479, 1610612993, 1073742081, 7516192510, 6442450940, 3145824]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 33, ∃ w < 33, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 33) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 33).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 12 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 33, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 33) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 33 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 33 ∧ s.testBit y = true}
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
    (sub : ∀ x < 33, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 33) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 12 < 33) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 17056597, 8572877994, 0, 0), (0, 33833813, 8556100778, 0, 0), (0, 6706196311, 1883738280, 0, 0), (0, 2164540758, 6425393833, 0, 0), (0, 2164541782, 6425392809, 0, 0), (0, 2181317974, 6408616617, 0, 0), (0, 6706195798, 1883738793, 0, 0), (0, 2164540758, 6425393321, 0, 0), (0, 2164540757, 6425393834, 0, 0), (0, 1896104148, 6693830443, 0, 0), (0, 1090797780, 7499136811, 0, 0), (0, 285491925, 8304442666, 0, 0), (0, 1912881364, 6677053227, 0, 0), (0, 8576856023, 13078568, 0, 0), (0, 8667188, 8581267403, 0, 0), (0, 1883521717, 6706412874, 0, 0), (0, 4311248436, 4278686155, 0, 0), (0, 245772, 8589688819, 0, 0), (0, 1883472557, 6706462034, 0, 0), (0, 2164541782, 6425392297, 0, 0), (0, 2181317974, 6408616105, 0, 0), (0, 6706196310, 1883738281, 0, 0), (0, 1896104148, 6681247531, 0, 0), (0, 1090797780, 7486553899, 0, 0), (0, 285491925, 8291859754, 0, 0), (0, 1912881364, 6664470315, 0, 0), (0, 8589438935, 495656, 0, 0), (0, 2164539732, 6425394859, 0, 0), (0, 2164540244, 6425394347, 0, 0), (0, 2164540756, 6425393835, 0, 0), (0, 2164541780, 6425392811, 0, 0), (0, 2164547924, 6425386667, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2164572500, 6425362091, 0, 0), (0, 2164605268, 6425329323, 0, 0), (0, 2164670804, 6425263787, 0, 0), (0, 2165064020, 6424870571, 0, 0), (0, 2165588308, 6424346283, 0, 0), (0, 2166636884, 6423297707, 0, 0), (0, 2168734036, 6421200555, 0, 0), (0, 2172928340, 6417006251, 0, 0), (0, 2198094164, 6391840427, 0, 0), (0, 2231648596, 6358285995, 0, 0), (0, 2298757460, 6291177131, 0, 0), (0, 2432975188, 6156959403, 0, 0), (0, 2701410644, 5888523947, 0, 0), (0, 3238281556, 5351653035, 0, 0), (0, 6459507028, 2130427563, 0, 0), (0, 17056084, 8572878507, 0, 0), (0, 17056596, 8572877995, 0, 0), (0, 17057108, 8572877483, 0, 0), (0, 17058132, 8572876459, 0, 0), (0, 17064276, 8572870315, 0, 0), (0, 17088852, 8572845739, 0, 0), (0, 17121620, 8572812971, 0, 0), (0, 17187156, 8572747435, 0, 0), (0, 17580372, 8572354219, 0, 0), (0, 18104660, 8571829931, 0, 0), (0, 19153236, 8570781355, 0, 0), (0, 21250388, 8568684203, 0, 0), (0, 25444692, 8564489899, 0, 0), (0, 50610516, 8539324075, 0, 0), (0, 84164948, 8505769643, 0, 0), (0, 151273812, 8438660779, 0, 0), (0, 285491540, 8304443051, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 553926996, 8036007595, 0, 0), (0, 1090797908, 7499136683, 0, 0), (0, 4312023380, 4277911211, 0, 0), (0, 134496340, 8455438251, 0, 0), (0, 151273556, 8438661035, 0, 0), (0, 184827988, 8405106603, 0, 0), (0, 251936852, 8337997739, 0, 0), (0, 251937364, 8337997227, 0, 0), (0, 251937876, 8337996715, 0, 0), (0, 251938900, 8337995691, 0, 0), (0, 251945044, 8337989547, 0, 0), (0, 251969620, 8337964971, 0, 0), (0, 252002388, 8337932203, 0, 0), (0, 252067924, 8337866667, 0, 0), (0, 252461140, 8337473451, 0, 0), (0, 252985428, 8336949163, 0, 0), (0, 254034004, 8335900587, 0, 0), (0, 256131156, 8333803435, 0, 0), (0, 260325460, 8329609131, 0, 0), (0, 1325678676, 7264255915, 0, 0), (0, 4546904148, 4043030443, 0, 0), (0, 251937365, 8337997226, 0, 0), (0, 251938391, 8337996200, 0, 0), (0, 1594114132, 6995820459, 0, 0), (0, 1862549588, 6727385003, 0, 0), (0, 2399421013, 6190513578, 0, 0), (0, 2113556, 8587821035, 0, 0), (0, 2375700, 8587558891, 0, 0), (0, 2899988, 8587034603, 0, 0), (0, 3948564, 8585986027, 0, 0), (0, 3949076, 8585985515, 0, 0), (0, 3949588, 8585985003, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3950612, 8585983979, 0, 0), (0, 3956756, 8585977835, 0, 0), (0, 3981332, 8585953259, 0, 0), (0, 4014100, 8585920491, 0, 0), (0, 4079636, 8585854955, 0, 0), (0, 12337172, 8577597419, 0, 0), (0, 4298915860, 4291018731, 0, 0), (0, 3949077, 8585985514, 0, 0), (0, 3950103, 8585984488, 0, 0), (0, 1882997397, 6706937194, 0, 0), (0, 1882997653, 6706936938, 0, 0), (0, 1887191701, 6702742890, 0, 0), (0, 1899774613, 6690159978, 0, 0), (0, 1916551829, 6673382762, 0, 0), (0, 1950106261, 6639828330, 0, 0), (0, 2017215125, 6572719466, 0, 0), (0, 2151432725, 6438501866, 0, 0), (0, 516, 8589934075, 0, 0), (0, 1028, 8589933563, 0, 0), (0, 2052, 8589932539, 0, 0), (0, 8196, 8589926395, 0, 0), (0, 517, 8589934074, 0, 0), (0, 1030, 8589933561, 0, 0), (0, 8587587559, 2330648, 0, 0), (0, 6425161381, 2164756826, 0, 0), (0, 8587784167, 2134040, 0, 0), (0, 8587751399, 2166808, 0, 0), (0, 16388, 8589918203, 0, 0), (0, 16900, 8589917691, 0, 0), (0, 17412, 8589917179, 0, 0), (0, 18436, 8589916155, 0, 0), (0, 24580, 8589910011, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 147460, 8589787131, 0, 0), (0, 16901, 8589917690, 0, 0), (0, 17927, 8589916664, 0, 0), (0, 8587603943, 2330648, 0, 0), (0, 6425177765, 2164756826, 0, 0), (0, 8587800551, 2134040, 0, 0), (0, 8587767783, 2166808, 0, 0), (0, 1908671221, 6681263370, 0, 0), (0, 1896088277, 6693846314, 0, 0), (0, 17040213, 8572894378, 0, 0), (0, 1896087764, 6681263915, 0, 0), (0, 2164524374, 6425410217, 0, 0), (0, 2164524374, 6425409705, 0, 0), (0, 6425202349, 2164732242, 0, 0), (0, 131084, 8589803507, 0, 0), (2, 13, 6425378467, 141, 142), (2, 0, 6425409705, 140, 143), (2, 9, 6425410217, 139, 144), (2, 5, 6681263915, 138, 145), (2, 30, 8572894378, 137, 146), (2, 23, 6693846314, 136, 147), (2, 17, 6681263370, 135, 148), (0, 1883275949, 6706658642, 0, 0), (0, 1883308717, 6706625874, 0, 0), (2, 13, 6425378467, 150, 151), (2, 2, 17040213, 149, 152), (2, 14, 8587767783, 134, 153), (2, 14, 8587800551, 133, 154), (2, 14, 6425177765, 132, 155), (2, 14, 8587603943, 131, 156), (2, 14, 17927, 130, 157), (2, 14, 16901, 129, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 147460, 128, 159), (2, 14, 24580, 127, 160), (2, 14, 18436, 126, 161), (2, 14, 17412, 125, 162), (2, 14, 16900, 124, 163), (2, 14, 16388, 123, 164), (2, 2, 8587751399, 122, 165), (2, 2, 8587784167, 121, 166), (2, 2, 6425161381, 120, 167), (2, 2, 8587587559, 119, 168), (2, 2, 1030, 118, 169), (2, 2, 517, 117, 170), (2, 2, 8196, 116, 171), (2, 2, 2052, 115, 172), (2, 2, 1028, 114, 173), (2, 2, 516, 113, 174), (2, 21, 2151432725, 112, 175), (2, 21, 2017215125, 111, 176), (2, 21, 1950106261, 110, 177), (2, 21, 1916551829, 109, 178), (2, 21, 1899774613, 108, 179), (2, 21, 1887191701, 107, 180), (2, 21, 1882997653, 106, 181), (2, 21, 1882997397, 105, 182), (2, 21, 3950103, 104, 183), (2, 21, 3949077, 103, 184), (2, 21, 4298915860, 102, 185), (2, 21, 12337172, 101, 186), (2, 21, 4079636, 100, 187), (2, 21, 4014100, 99, 188), (2, 21, 3981332, 98, 189), (2, 21, 3956756, 97, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 21, 3950612, 96, 191), (2, 21, 3949588, 95, 192), (2, 21, 3949076, 94, 193), (2, 21, 3948564, 93, 194), (2, 21, 2899988, 92, 195), (2, 21, 2375700, 91, 196), (2, 21, 2113556, 90, 197), (2, 27, 2399421013, 89, 198), (2, 27, 1862549588, 88, 199), (2, 27, 1594114132, 87, 200), (2, 27, 251938391, 86, 201), (2, 27, 251937365, 85, 202), (2, 27, 4546904148, 84, 203), (2, 27, 1325678676, 83, 204), (2, 27, 260325460, 82, 205), (2, 27, 256131156, 81, 206), (2, 27, 254034004, 80, 207), (2, 27, 252985428, 79, 208), (2, 27, 252461140, 78, 209), (2, 27, 252067924, 77, 210), (2, 27, 252002388, 76, 211), (2, 27, 251969620, 75, 212), (2, 27, 251945044, 74, 213), (2, 27, 251938900, 73, 214), (2, 27, 251937876, 72, 215), (2, 27, 251937364, 71, 216), (2, 27, 251936852, 70, 217), (2, 27, 184827988, 69, 218), (2, 27, 151273556, 68, 219), (2, 27, 134496340, 67, 220), (2, 8, 4312023380, 66, 221), (2, 8, 1090797908, 65, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 553926996, 64, 223), (2, 8, 285491540, 63, 224), (2, 8, 151273812, 62, 225), (2, 8, 84164948, 61, 226), (2, 8, 50610516, 60, 227), (2, 8, 25444692, 59, 228), (2, 8, 21250388, 58, 229), (2, 8, 19153236, 57, 230), (2, 8, 18104660, 56, 231), (2, 8, 17580372, 55, 232), (2, 8, 17187156, 54, 233), (2, 8, 17121620, 53, 234), (2, 8, 17088852, 52, 235), (2, 8, 17064276, 51, 236), (2, 8, 17058132, 50, 237), (2, 8, 17057108, 49, 238), (2, 8, 17056596, 48, 239), (2, 8, 17056084, 47, 240), (2, 31, 6459507028, 46, 241), (2, 31, 3238281556, 45, 242), (2, 31, 2701410644, 44, 243), (2, 31, 2432975188, 43, 244), (2, 31, 2298757460, 42, 245), (2, 31, 2231648596, 41, 246), (2, 31, 2198094164, 40, 247), (2, 31, 2172928340, 39, 248), (2, 31, 2168734036, 38, 249), (2, 31, 2166636884, 37, 250), (2, 31, 2165588308, 36, 251), (2, 31, 2165064020, 35, 252), (2, 31, 2164670804, 34, 253), (2, 31, 2164605268, 33, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 31, 2164572500, 32, 255), (2, 31, 2164547924, 31, 256), (2, 31, 2164541780, 30, 257), (2, 31, 2164540756, 29, 258), (2, 31, 2164540244, 28, 259), (2, 31, 2164539732, 27, 260), (2, 5, 495656, 26, 261), (2, 5, 6664470315, 25, 262), (2, 5, 8291859754, 24, 263), (2, 5, 7486553899, 23, 264), (2, 5, 6681247531, 22, 265), (2, 0, 1883738281, 21, 266), (2, 0, 6408616105, 20, 267), (2, 0, 6425392297, 19, 268), (2, 13, 6706462034, 18, 269), (2, 13, 8589688819, 17, 270), (2, 17, 4278686155, 16, 271), (2, 17, 6706412874, 15, 272), (2, 17, 8581267403, 14, 273), (2, 23, 13078568, 13, 274), (2, 23, 6677053227, 12, 275), (2, 23, 8304442666, 11, 276), (2, 23, 7499136811, 10, 277), (2, 23, 6693830443, 9, 278), (2, 30, 6425393834, 8, 279), (2, 0, 6425393321, 7, 280), (2, 9, 1883738793, 6, 281), (2, 9, 6408616617, 5, 282), (2, 9, 6425392809, 4, 283), (2, 9, 6425393833, 3, 284), (2, 30, 1883738280, 2, 285), (2, 30, 8556100778, 1, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 30, 8572877994, 0, 287)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 33) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 33) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 33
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
    (sub : ∀ x < 33, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 33) (hI : Inv m d)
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
    (List.range 33).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 33).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 33).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 33) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 33, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 33, (∀ w ∈ m x, w < 33 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 145 288 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 33, (∀ w ∈ m v, w < 33 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 33, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 145 288 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30828

theorem PEqualNP.Outside.L_lib_30828 : let N : List (List ℕ) := [[1, 9], [10, 11, 12, 13], [3, 14], [15, 16, 17], [18, 19, 20, 21, 32], [22, 23], [24, 25, 26, 27], [28, 29, 30], [0, 31], [1, 2], [2, 3, 11, 12, 13], [2, 3, 12, 13], [2, 3, 13], [2, 3], [3, 4], [4, 5, 16, 17], [4, 5, 17], [4, 5], [5, 6, 19, 20, 21, 32], [5, 6, 20, 21], [5, 6, 21], [5, 6], [6, 7, 23], [6, 7], [7, 8, 25, 26, 27], [7, 8, 26, 27], [7, 8, 27], [7, 8], [0, 8, 29, 30], [0, 8, 30], [0, 8], [0, 1], [5, 6, 20, 21]]
∀ M : List (List ℕ), M.length = 33 →
  (∀ v : ℕ, v < 33 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 33 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30828.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
