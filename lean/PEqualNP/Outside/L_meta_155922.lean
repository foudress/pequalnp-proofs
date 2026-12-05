import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155922_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.and, [12, 2]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155922_aux

theorem PEqualNP.Outside.L_meta_155922 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640789901312000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_155922_aux.witness, PEqualNP.Outside.L_meta_155922_aux.basis, by decide, ?_⟩
  decide +kernel
