import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142252_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142252_aux

theorem PEqualNP.Outside.L_meta_142252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281479524323087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142252_aux.witness, PEqualNP.Outside.L_meta_142252_aux.basis, by decide, ?_⟩
  decide +kernel
