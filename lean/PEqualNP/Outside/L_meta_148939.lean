import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148939_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148939_aux

theorem PEqualNP.Outside.L_meta_148939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085226222952120319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148939_aux.witness, PEqualNP.Outside.L_meta_148939_aux.basis, by decide, ?_⟩
  decide +kernel
