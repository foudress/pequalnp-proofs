import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142548_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142548_aux

theorem PEqualNP.Outside.L_meta_142548 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222193370114735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142548_aux.witness, PEqualNP.Outside.L_meta_142548_aux.basis, by decide, ?_⟩
  decide +kernel
