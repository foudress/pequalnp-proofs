import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53634

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [10, 5]⟩,
      ⟨GateOp.or, [2, 6]⟩,
      ⟨GateOp.or, [12, 11]⟩,
      ⟨GateOp.or, [12, 8]⟩,
      ⟨GateOp.or, [14, 9]⟩,
      ⟨GateOp.and, [15, 11]⟩,
      ⟨GateOp.or, [16, 3]⟩,
      ⟨GateOp.or, [17, 7]⟩,
      ⟨GateOp.and, [18, 13]⟩,
      ⟨GateOp.or, [19, 4]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (1884029 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53634

theorem PEqualNP.Outside.L_meta_53634 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1884029 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53634.ckt, PEqualNP.Outside.L_meta_53634.mono, by decide, PEqualNP.Outside.L_meta_53634.rep⟩
