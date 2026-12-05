import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143811_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143811_aux

theorem PEqualNP.Outside.L_meta_143811 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925738098196599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143811_aux.witness, PEqualNP.Outside.L_meta_143811_aux.basis, by decide, ?_⟩
  decide +kernel
