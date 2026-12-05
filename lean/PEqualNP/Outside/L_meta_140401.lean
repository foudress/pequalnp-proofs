import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140401_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140401_aux

theorem PEqualNP.Outside.L_meta_140401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889101254852870144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140401_aux.witness, PEqualNP.Outside.L_meta_140401_aux.basis, by decide, ?_⟩
  decide +kernel
