import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141294_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141294_aux

theorem PEqualNP.Outside.L_meta_141294 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197782430302994432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141294_aux.witness, PEqualNP.Outside.L_meta_141294_aux.basis, by decide, ?_⟩
  decide +kernel
