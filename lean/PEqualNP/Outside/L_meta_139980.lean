import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139980_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139980_aux

theorem PEqualNP.Outside.L_meta_139980 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12307399677712313036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139980_aux.witness, PEqualNP.Outside.L_meta_139980_aux.basis, by decide, ?_⟩
  decide +kernel
