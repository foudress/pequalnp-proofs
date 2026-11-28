import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54368

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [6, 5]⟩,
      ⟨GateOp.or, [7, 8]⟩,
      ⟨GateOp.or, [2, 11]⟩,
      ⟨GateOp.or, [9, 1]⟩,
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [12, 3]⟩,
      ⟨GateOp.or, [10, 0]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.and, [14, 15]⟩,
      ⟨GateOp.and, [17, 16]⟩,
      ⟨GateOp.or, [18, 19]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (292792 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_54368

theorem PEqualNP.Outside.L_meta_54368 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (292792 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_54368.ckt, PEqualNP.Outside.L_meta_54368.mono, by decide, PEqualNP.Outside.L_meta_54368.rep⟩
