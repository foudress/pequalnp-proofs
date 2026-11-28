import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53539

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [10, 7]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [12, 5]⟩,
      ⟨GateOp.or, [13, 0]⟩,
      ⟨GateOp.or, [13, 8]⟩,
      ⟨GateOp.or, [15, 9]⟩,
      ⟨GateOp.and, [16, 11]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.and, [18, 14]⟩,
      ⟨GateOp.or, [19, 17]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (838903 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53539

theorem PEqualNP.Outside.L_meta_53539 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (838903 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53539.ckt, PEqualNP.Outside.L_meta_53539.mono, by decide, PEqualNP.Outside.L_meta_53539.rep⟩
