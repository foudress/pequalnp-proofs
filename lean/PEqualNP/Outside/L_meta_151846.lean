import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151846_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151846_aux

theorem PEqualNP.Outside.L_meta_151846 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917353102843597040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151846_aux.witness, PEqualNP.Outside.L_meta_151846_aux.basis, by decide, ?_⟩
  decide +kernel
