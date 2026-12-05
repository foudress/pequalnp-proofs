import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143076_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143076_aux

theorem PEqualNP.Outside.L_meta_143076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432081677410308095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_143076_aux.witness, PEqualNP.Outside.L_meta_143076_aux.basis, by decide, ?_⟩
  decide +kernel
