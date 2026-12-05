import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143722_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 2]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143722_aux

theorem PEqualNP.Outside.L_meta_143722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229719139968940280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143722_aux.witness, PEqualNP.Outside.L_meta_143722_aux.basis, by decide, ?_⟩
  decide +kernel
