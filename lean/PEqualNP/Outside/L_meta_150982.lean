import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150982_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [10, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150982_aux

theorem PEqualNP.Outside.L_meta_150982 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17071141640225161216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_150982_aux.witness, PEqualNP.Outside.L_meta_150982_aux.basis, by decide, ?_⟩
  decide +kernel
