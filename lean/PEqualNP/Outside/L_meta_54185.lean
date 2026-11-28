import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54185

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [10, 1]⟩,
      ⟨GateOp.or, [11, 5]⟩,
      ⟨GateOp.or, [2, 6]⟩,
      ⟨GateOp.or, [13, 7]⟩,
      ⟨GateOp.or, [14, 8]⟩,
      ⟨GateOp.and, [15, 12]⟩,
      ⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.and, [17, 10]⟩,
      ⟨GateOp.or, [18, 16]⟩
    ],
    output := 19 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (276284 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_54185

theorem PEqualNP.Outside.L_meta_54185 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (276284 : ℕ).testBit (6 * u.val + v.val)) 10 :=
  ⟨PEqualNP.Outside.L_meta_54185.ckt, PEqualNP.Outside.L_meta_54185.mono, by decide, PEqualNP.Outside.L_meta_54185.rep⟩
