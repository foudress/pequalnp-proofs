import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140460_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140460_aux

theorem PEqualNP.Outside.L_meta_140460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987926782475226367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140460_aux.witness, PEqualNP.Outside.L_meta_140460_aux.basis, by decide, ?_⟩
  decide +kernel
