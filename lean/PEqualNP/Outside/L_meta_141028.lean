import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141028_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141028_aux

theorem PEqualNP.Outside.L_meta_141028 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335600738056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_141028_aux.witness, PEqualNP.Outside.L_meta_141028_aux.basis, by decide, ?_⟩
  decide +kernel
