import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147337_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147337_aux

theorem PEqualNP.Outside.L_meta_147337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674533894046916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147337_aux.witness, PEqualNP.Outside.L_meta_147337_aux.basis, by decide, ?_⟩
  decide +kernel
