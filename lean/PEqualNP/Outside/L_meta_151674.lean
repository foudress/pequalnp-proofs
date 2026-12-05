import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151674_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151674_aux

theorem PEqualNP.Outside.L_meta_151674 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072278966323 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151674_aux.witness, PEqualNP.Outside.L_meta_151674_aux.basis, by decide, ?_⟩
  decide +kernel
