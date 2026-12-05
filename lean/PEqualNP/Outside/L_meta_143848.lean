import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143848_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [7, 5]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143848_aux

theorem PEqualNP.Outside.L_meta_143848 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069427953868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143848_aux.witness, PEqualNP.Outside.L_meta_143848_aux.basis, by decide, ?_⟩
  decide +kernel
