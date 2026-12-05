import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145290_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145290_aux

theorem PEqualNP.Outside.L_meta_145290 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650241559014056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145290_aux.witness, PEqualNP.Outside.L_meta_145290_aux.basis, by decide, ?_⟩
  decide +kernel
