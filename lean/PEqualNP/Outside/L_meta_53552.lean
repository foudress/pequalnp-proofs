import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53552

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [2, 8]⟩,
      ⟨GateOp.and, [12, 11]⟩,
      ⟨GateOp.or, [5, 11]⟩,
      ⟨GateOp.or, [10, 13]⟩,
      ⟨GateOp.or, [2, 14]⟩,
      ⟨GateOp.or, [3, 15]⟩,
      ⟨GateOp.and, [16, 17]⟩,
      ⟨GateOp.or, [18, 0]⟩
    ],
    output := 19 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (841535 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53552

theorem PEqualNP.Outside.L_meta_53552 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (841535 : ℕ).testBit (6 * u.val + v.val)) 10 :=
  ⟨PEqualNP.Outside.L_meta_53552.ckt, PEqualNP.Outside.L_meta_53552.mono, by decide, PEqualNP.Outside.L_meta_53552.rep⟩
