import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147249_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147249_aux

theorem PEqualNP.Outside.L_meta_147249 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973488400990156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147249_aux.witness, PEqualNP.Outside.L_meta_147249_aux.basis, by decide, ?_⟩
  decide +kernel
