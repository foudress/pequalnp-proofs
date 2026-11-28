import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54364

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [8, 7]⟩,
      ⟨GateOp.or, [5, 10]⟩,
      ⟨GateOp.or, [11, 3]⟩,
      ⟨GateOp.or, [2, 9]⟩,
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [6, 14]⟩,
      ⟨GateOp.or, [15, 5]⟩,
      ⟨GateOp.and, [13, 16]⟩,
      ⟨GateOp.or, [1, 14]⟩,
      ⟨GateOp.and, [18, 12]⟩,
      ⟨GateOp.or, [17, 19]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (292538 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_54364

theorem PEqualNP.Outside.L_meta_54364 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (292538 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_54364.ckt, PEqualNP.Outside.L_meta_54364.mono, by decide, PEqualNP.Outside.L_meta_54364.rep⟩
