import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147625_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147625_aux

theorem PEqualNP.Outside.L_meta_147625 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723568080420095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147625_aux.witness, PEqualNP.Outside.L_meta_147625_aux.basis, by decide, ?_⟩
  decide +kernel
