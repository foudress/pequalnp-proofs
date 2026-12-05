import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147968_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147968_aux

theorem PEqualNP.Outside.L_meta_147968 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446603888132915328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147968_aux.witness, PEqualNP.Outside.L_meta_147968_aux.basis, by decide, ?_⟩
  decide +kernel
