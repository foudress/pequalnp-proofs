import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148512_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148512_aux

theorem PEqualNP.Outside.L_meta_148512 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18075472914279889624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148512_aux.witness, PEqualNP.Outside.L_meta_148512_aux.basis, by decide, ?_⟩
  decide +kernel
