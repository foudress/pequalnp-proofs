import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148171_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148171_aux

theorem PEqualNP.Outside.L_meta_148171 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740762087649520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148171_aux.witness, PEqualNP.Outside.L_meta_148171_aux.basis, by decide, ?_⟩
  decide +kernel
