import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147164_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147164_aux

theorem PEqualNP.Outside.L_meta_147164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427603264187662216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147164_aux.witness, PEqualNP.Outside.L_meta_147164_aux.basis, by decide, ?_⟩
  decide +kernel
