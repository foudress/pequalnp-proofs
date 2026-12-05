import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140260_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140260_aux

theorem PEqualNP.Outside.L_meta_140260 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443363011028843760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140260_aux.witness, PEqualNP.Outside.L_meta_140260_aux.basis, by decide, ?_⟩
  decide +kernel
