import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139887_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [4, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139887_aux

theorem PEqualNP.Outside.L_meta_139887 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518678120763648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_139887_aux.witness, PEqualNP.Outside.L_meta_139887_aux.basis, by decide, ?_⟩
  decide +kernel
