import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53542

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.and, [10, 11]⟩,
      ⟨GateOp.or, [0, 12]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [15, 3]⟩,
      ⟨GateOp.and, [14, 16]⟩,
      ⟨GateOp.or, [13, 17]⟩
    ],
    output := 18 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (840639 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53542

theorem PEqualNP.Outside.L_meta_53542 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (840639 : ℕ).testBit (6 * u.val + v.val)) 9 :=
  ⟨PEqualNP.Outside.L_meta_53542.ckt, PEqualNP.Outside.L_meta_53542.mono, by decide, PEqualNP.Outside.L_meta_53542.rep⟩
