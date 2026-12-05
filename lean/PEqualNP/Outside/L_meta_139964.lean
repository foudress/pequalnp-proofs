import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139964_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139964_aux

theorem PEqualNP.Outside.L_meta_139964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153245067970674687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139964_aux.witness, PEqualNP.Outside.L_meta_139964_aux.basis, by decide, ?_⟩
  decide +kernel
