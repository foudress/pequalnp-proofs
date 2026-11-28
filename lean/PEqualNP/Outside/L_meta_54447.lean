import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54447

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 0]⟩,
      ⟨GateOp.or, [6, 5]⟩,
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [10, 12]⟩,
      ⟨GateOp.or, [3, 11]⟩,
      ⟨GateOp.or, [8, 10]⟩,
      ⟨GateOp.and, [0, 9]⟩,
      ⟨GateOp.and, [12, 15]⟩,
      ⟨GateOp.or, [7, 14]⟩,
      ⟨GateOp.and, [18, 13]⟩,
      ⟨GateOp.or, [19, 17]⟩,
      ⟨GateOp.or, [16, 20]⟩
    ],
    output := 21 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (325551 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_54447

theorem PEqualNP.Outside.L_meta_54447 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (325551 : ℕ).testBit (6 * u.val + v.val)) 12 :=
  ⟨PEqualNP.Outside.L_meta_54447.ckt, PEqualNP.Outside.L_meta_54447.mono, by decide, PEqualNP.Outside.L_meta_54447.rep⟩
