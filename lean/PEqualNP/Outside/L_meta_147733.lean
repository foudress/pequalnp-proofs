import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147733_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147733_aux

theorem PEqualNP.Outside.L_meta_147733 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574392332281230259 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147733_aux.witness, PEqualNP.Outside.L_meta_147733_aux.basis, by decide, ?_⟩
  decide +kernel
