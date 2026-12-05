import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148702_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148702_aux

theorem PEqualNP.Outside.L_meta_148702 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322083230534656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148702_aux.witness, PEqualNP.Outside.L_meta_148702_aux.basis, by decide, ?_⟩
  decide +kernel
