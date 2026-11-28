import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53583

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [4, 0]⟩,
      ⟨GateOp.or, [1, 9]⟩,
      ⟨GateOp.and, [11, 10]⟩,
      ⟨GateOp.or, [3, 12]⟩,
      ⟨GateOp.or, [7, 13]⟩,
      ⟨GateOp.or, [8, 14]⟩,
      ⟨GateOp.or, [10, 5]⟩,
      ⟨GateOp.or, [2, 16]⟩,
      ⟨GateOp.or, [1, 17]⟩,
      ⟨GateOp.or, [6, 15]⟩,
      ⟨GateOp.and, [19, 18]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (903036 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53583

theorem PEqualNP.Outside.L_meta_53583 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (903036 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53583.ckt, PEqualNP.Outside.L_meta_53583.mono, by decide, PEqualNP.Outside.L_meta_53583.rep⟩
