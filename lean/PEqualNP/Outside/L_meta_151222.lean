import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151222_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151222_aux

theorem PEqualNP.Outside.L_meta_151222 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073693167615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151222_aux.witness, PEqualNP.Outside.L_meta_151222_aux.basis, by decide, ?_⟩
  decide +kernel
