import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139370_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 4]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139370_aux

theorem PEqualNP.Outside.L_meta_139370 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157106326901817344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139370_aux.witness, PEqualNP.Outside.L_meta_139370_aux.basis, by decide, ?_⟩
  decide +kernel
