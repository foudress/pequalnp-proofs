import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53524

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [10, 5]⟩,
      ⟨GateOp.or, [1, 6]⟩,
      ⟨GateOp.or, [12, 11]⟩,
      ⟨GateOp.or, [12, 3]⟩,
      ⟨GateOp.and, [14, 11]⟩,
      ⟨GateOp.or, [15, 2]⟩,
      ⟨GateOp.or, [16, 7]⟩,
      ⟨GateOp.or, [17, 8]⟩,
      ⟨GateOp.or, [18, 9]⟩,
      ⟨GateOp.and, [19, 13]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (818940 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53524

theorem PEqualNP.Outside.L_meta_53524 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (818940 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53524.ckt, PEqualNP.Outside.L_meta_53524.mono, by decide, PEqualNP.Outside.L_meta_53524.rep⟩
