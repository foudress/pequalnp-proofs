import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147238_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147238_aux

theorem PEqualNP.Outside.L_meta_147238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38281455835021512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147238_aux.witness, PEqualNP.Outside.L_meta_147238_aux.basis, by decide, ?_⟩
  decide +kernel
