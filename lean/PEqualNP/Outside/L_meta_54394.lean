import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54394

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [8, 2]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [7, 1]⟩,
      ⟨GateOp.or, [6, 11]⟩,
      ⟨GateOp.or, [9, 10]⟩,
      ⟨GateOp.or, [12, 14]⟩,
      ⟨GateOp.and, [15, 13]⟩,
      ⟨GateOp.and, [10, 12]⟩,
      ⟨GateOp.or, [17, 16]⟩,
      ⟨GateOp.or, [18, 4]⟩
    ],
    output := 19 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (325113 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_54394

theorem PEqualNP.Outside.L_meta_54394 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (325113 : ℕ).testBit (6 * u.val + v.val)) 10 :=
  ⟨PEqualNP.Outside.L_meta_54394.ckt, PEqualNP.Outside.L_meta_54394.mono, by decide, PEqualNP.Outside.L_meta_54394.rep⟩
